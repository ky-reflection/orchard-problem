#pragma once

#include "grid_wiring_order.hpp"

#include <algorithm>
#include <optional>
#include <unordered_set>
#include <utility>
#include <vector>

// Sort one sector with a bounded number of ordinary crossings beyond parity.
// Each prescribed direction swaps all adjacent pairs outside its omissions.
class FourLineSector {
public:
    FourLineSector(int size, int limit) : size(size), limit(limit) {}

    Verdict check(Order order, Mask first, Mask second, bool& graph_passed, int excess = 0) {
        const InversionGraph graph(order, size);
        const int ordinary_wires = std::popcount(mismatch_ranks(order, size) ^ first ^ second);
        const int paired = (std::popcount(first) + std::popcount(second)) / 2;
        const int remaining = graph.inversion_count(size) - paired - ordinary_wires / 2 - excess;
        if ((ordinary_wires & 1) || remaining < 0 || remaining % 3) return Verdict::impossible;
        if (!(first | second) && !(excess ? graph.forced_excess(size) <= excess : graph.ordinary_matching(size))) {
            return Verdict::impossible;
        }
        graph_passed = true;
        seen.clear();
        return visit(order, first, second, excess);
    }

    static Mask mismatch_ranks(const Order& order, int size) {
        Mask mismatches = 0;
        for (int index = 0; index < size; ++index) {
            if ((index ^ order[index]) & 1) mismatches |= 1U << order[index];
        }
        return mismatches;
    }

private:
    int size, limit;
    std::unordered_set<Key, KeyHash> seen;

    static Mask pair_positions(const Order& order, Mask active, int begin, int end) {
        Mask starts = 0;
        for (int i = begin; i <= end; ++i) {
            if (!(active & (1U << order[i]))) continue;
            if (i == end || !(active & (1U << order[i + 1])) || order[i] < order[i + 1]) return 0;
            starts |= 1U << i;
            ++i;
        }
        return starts;
    }

    static void flip(Order& order, Mask starts) {
        for (; starts; starts &= starts - 1) {
            const int i = std::countr_zero(starts);
            std::swap(order[i], order[i + 1]);
        }
    }

    Verdict visit(Order& order, Mask first, Mask second, int excess) {
        int begin = 0;
        while (begin < size && order[begin] == begin) {
            if ((first | second) & (1U << begin)) return Verdict::impossible;
            ++begin;
        }
        if (begin == size) return excess ? Verdict::impossible : Verdict::possible;

        // The other inversion blocks cannot cross this one. Each can carry
        // out its portion of a prescribed reversal at the same global time.
        int end = begin, largest = order[begin];
        while (largest > end) largest = std::max(largest, order[++end]);
        const Mask block = ((1U << (end + 1)) - 1) ^ ((1U << begin) - 1);
        const Mask active_first = first & block, active_second = second & block;
        if ((std::popcount(active_first) | std::popcount(active_second)) & 1) return Verdict::impossible;

        Key key{0, (static_cast<std::uint64_t>(excess) << (2 * size)) |
                       (static_cast<std::uint64_t>(first) << size) | second};
        for (int i = 0; i < size; ++i) key.low = (key.low << 4) | static_cast<unsigned>(order[i]);
        if (seen.contains(key)) return Verdict::impossible;
        if (seen.size() == static_cast<std::size_t>(limit)) return Verdict::budget;
        seen.insert(key);

        if (const Mask active = active_first ? active_first : active_second; active) {
            if (const Mask starts = pair_positions(order, active, begin, end); starts) {
                flip(order, starts);
                const Verdict result = active_first ? visit(order, first ^ active, second, excess)
                                                    : visit(order, first, second ^ active, excess);
                flip(order, starts);
                if (result != Verdict::impossible) return result;
            }
        }
        const Mask parity = first ^ second;
        for (int i = begin; i < end; ++i) {
            const int a = order[i], b = order[i + 1];
            if (a < b) continue;
            const int cost = 2 - ((i ^ a ^ (parity >> a)) & 1) - (((i + 1) ^ b ^ (parity >> b)) & 1);
            if (cost <= excess) {
                std::swap(order[i], order[i + 1]);
                const Verdict result = visit(order, first, second, excess - cost);
                std::swap(order[i], order[i + 1]);
                if (result != Verdict::impossible) return result;
            }
            if (i + 2 <= end && b > order[i + 2]) {
                std::swap(order[i], order[i + 2]);
                const Verdict result = visit(order, first, second, excess);
                std::swap(order[i], order[i + 2]);
                if (result != Verdict::impossible) return result;
            }
        }
        return Verdict::impossible;
    }
};

class FourLineSearch {
public:
    FourLineSearch(int size, int limit, int degree = 4)
        : size(size), degree(degree), full((1U << size) - 1), sector(size, limit),
          one_omission(degree == 2 ? pairs(full) : std::vector<Mask>{0}) {}

    Verdict check(const Order& first, const Order& second, bool& graph_passed) {
        const Mask a = FourLineSector::mismatch_ranks(first, size);
        const Mask b = FourLineSector::mismatch_ranks(second, size);
        if (degree != 4) return sparse_omissions(first, a, second, b, graph_passed);
        const Verdict in_first = together(first, a, second, graph_passed);
        if (in_first == Verdict::possible) return in_first;
        const Verdict in_second = together(second, b, first, graph_passed);
        if (in_second == Verdict::possible) return in_second;
        const Verdict part_a = apart(first, a, graph_passed);
        const Verdict part_b = part_a == Verdict::impossible ? Verdict::impossible : apart(second, b, graph_passed);
        const Verdict split = both(part_a, part_b);
        if (split != Verdict::impossible) return split;
        return in_first == Verdict::budget || in_second == Verdict::budget ? Verdict::budget : Verdict::impossible;
    }

private:
    int size, degree;
    Mask full;
    FourLineSector sector;
    std::vector<Mask> one_omission;

    struct Axis {
        const Order& order;
        InversionGraph graph;
        Mask mismatch;
        int inversions;
        Inversions blocks{};
        std::array<std::optional<Verdict>, 6> regular{};
        std::optional<Order> forced;

        Axis(const Order& order, Mask mismatch, int size)
            : order(order), graph(order, size), mismatch(mismatch), inversions(graph.inversion_count(size)) {
            int block = 0;
            for (int begin = 0, end = 0; begin < size; begin = ++end) {
                int largest = order[begin];
                while (end < largest) largest = std::max(largest, order[++end]);
                blocks[block++] = ((1U << (end + 1)) - 1) ^ ((1U << begin) - 1);
            }
        }
    };

    struct Layout {
        Axis& axis;
        Mask first = 0, second = 0;

        Layout with(Mask a, Mask b = 0) const {
            return {axis, a, b};
        }

        int ordinary_minimum() const {
            return std::popcount(axis.mismatch ^ first ^ second) / 2;
        }

        int remaining_inversions() const {
            return axis.inversions - (std::popcount(first) + std::popcount(second)) / 2 - ordinary_minimum();
        }
    };

    static std::vector<Mask> pairs(Mask eligible) {
        std::vector<Mask> result;
        for (Mask todo = eligible; todo; todo &= todo - 1) {
            const Mask first = todo & -todo;
            for (Mask rest = todo ^ first; rest; rest &= rest - 1) result.push_back(first | (rest & -rest));
        }
        return result;
    }

    static Verdict both(Verdict a, Verdict b) {
        if (a == Verdict::impossible || b == Verdict::impossible) return Verdict::impossible;
        return a == Verdict::possible && b == Verdict::possible ? Verdict::possible : Verdict::budget;
    }

    Verdict check_layout(Layout layout, int excess, bool& graph_passed) {
        auto& [axis, first, second] = layout;
        std::optional<Verdict>* regular = nullptr;
        if (second == 0 && (first == 0 || first == full)) {
            regular = &axis.regular[excess + (first == full ? 3 : 0)];
            if (*regular) return **regular;
        }
        Verdict verdict = Verdict::impossible;
        if (supports_layout(layout, excess)) {
            verdict = sector.check(axis.order, first, second, graph_passed, excess);
        }
        if (regular) *regular = verdict;
        return verdict;
    }

    bool supports_layout(Layout layout, int excess) {
        auto& [axis, first, second] = layout;
        for (const Mask block : axis.blocks) {
            if (!block) break;
            if ((std::popcount(first & block) | std::popcount(second & block)) & 1) return false;
        }
        if (!axis.forced) axis.forced = axis.graph.forced_degrees(size);
        const Mask ordinary = axis.mismatch ^ first ^ second;
        int required_extra = 0;
        for (int position = 0; position < size; ++position) {
            const int rank = axis.order[position];
            // The masks use destination ranks and the graph uses start positions.
            const int bundled = ((first >> rank) & 1) + ((second >> rank) & 1);
            const int mismatch = (ordinary >> rank) & 1;
            if (std::popcount(axis.graph.edges[position]) < bundled + mismatch) return false;
            // An inversion in no graph triangle cannot be a three-wire
            // crossing. At most one per pending direction can use this wire.
            const int forced_ordinary = std::max(0, (*axis.forced)[position] - bundled);
            required_extra += (forced_ordinary + 1 - mismatch) / 2;
            if (required_extra > excess) return false;
        }
        return true;
    }

    Verdict partition(Layout a, Layout b, bool& graph_passed) {
        const int extra = 10 - degree - a.ordinary_minimum() - b.ordinary_minimum();
        const int left = a.remaining_inversions() % 3;
        const int right = extra - left;
        if (left < 0 || right < 0 || right > 2 || b.remaining_inversions() < right ||
            (b.remaining_inversions() - right) % 3) return Verdict::impossible;
        // There are at most two extra ordinary swaps. The residue fixes
        // the only possible assignment of those swaps to the sectors.
        const Verdict vb = check_layout(b, right, graph_passed);
        if (vb == Verdict::impossible) return vb;
        return both(check_layout(a, left, graph_passed), vb);
    }

    Verdict sparse_omissions(const Order& first, Mask a, const Order& second, Mask b, bool& graph_passed) {
        Axis axis_a(first, a, size), axis_b(second, b, size);
        const Layout axes[2] = {{axis_a}, {axis_b}};
        Verdict result = Verdict::impossible;
        auto try_layout = [&](Layout special, Layout plain) {
            const Verdict current = partition(special, plain, graph_passed);
            if (current == Verdict::budget) result = current;
            return current == Verdict::possible;
        };
        for (Mask omit : one_omission) {
            const Mask partial = full ^ omit;
            for (int i = 0; i < 2; ++i) {
                const auto& special = axes[i];
                const auto& plain = axes[i ^ 1];
                if (try_layout(special.with(partial), plain.with(full)) ||
                    try_layout(special.with(full, partial), plain) ||
                    (omit && try_layout(special.with(partial, full), plain))) return Verdict::possible;
            }
        }
        return result;
    }

    Verdict together(const Order& order, Mask mismatch, const Order& plain, bool& graph_passed) {
        if (std::popcount(mismatch) < 4) return Verdict::impossible;
        const int inversions = InversionGraph(order, size).inversion_count(size);
        const int rest = inversions - (size - 2) - (std::popcount(mismatch) - 4) / 2;
        if (rest < 0 || rest % 3) return Verdict::impossible;
        const Verdict ordinary = sector.check(plain, 0, 0, graph_passed);
        if (ordinary == Verdict::impossible) return ordinary;
        const auto omissions = pairs(mismatch);
        Verdict result = Verdict::impossible;
        for (Mask a : omissions) {
            for (Mask b : omissions) {
                if (a & b) continue;
                const Verdict combined = both(ordinary, sector.check(order, full ^ a, full ^ b, graph_passed));
                if (combined == Verdict::possible) return combined;
                if (combined == Verdict::budget) result = combined;
            }
        }
        return result;
    }

    Verdict apart(const Order& order, Mask mismatch, bool& graph_passed) {
        const Mask eligible = full ^ mismatch;
        if (std::popcount(eligible) < 2) return Verdict::impossible;
        const int inversions = InversionGraph(order, size).inversion_count(size);
        const int rest = inversions - (size - 2) / 2 - (std::popcount(eligible) - 2) / 2;
        if (rest < 0 || rest % 3) return Verdict::impossible;
        Verdict result = Verdict::impossible;
        for (Mask omit : pairs(eligible)) {
            const Verdict current = sector.check(order, full ^ omit, 0, graph_passed);
            if (current == Verdict::possible) return current;
            if (current == Verdict::budget) result = current;
        }
        return result;
    }
};
