#pragma once

#include "grid_wiring_order.hpp"

#include <algorithm>
#include <cassert>
#include <utility>
#include <vector>

class UnbundledWiring {
public:
    UnbundledWiring(int size, int limit, bool factor = false, bool forbid_contractible = false)
        : size(size), limit(limit), factor(factor || forbid_contractible),
          forbid_contractible(forbid_contractible) {}

    Verdict check_pair(const Order& first, const Order& second, int excess, bool& graph_passed) {
        const InversionGraph a(first, size), b(second, size);
        Verdict outcome = Verdict::impossible;
        const int first_residue = excess ? a.ordinary_residue(size) : 0;
        const int second_residue = excess ? b.ordinary_residue(size) : 0;
        for (int left = first_residue; left <= excess; left += 3) {
            const int right = excess - left;
            if (right % 3 != second_residue) continue;
            if (!a.allows_excess(size, left) || !b.allows_excess(size, right)) continue;
            graph_passed = true;
            const bool first_is_cheaper = left <= right;
            const Verdict va = first_is_cheaper ? check(first, left, a) : check(second, right, b);
            if (va == Verdict::impossible) continue;
            const Verdict vb = first_is_cheaper ? check(second, right, b) : check(first, left, a);
            if (va == Verdict::impossible || vb == Verdict::impossible) continue;
            if (va == Verdict::possible && vb == Verdict::possible) {
                outcome = Verdict::possible;
                break;
            }
            outcome = Verdict::budget;
        }
        return outcome;
    }

private:
    class Cache {
    public:
        std::size_t size() const { return used; }

        void clear() {
            slots.assign(initial_capacity, {});
            used = 0;
        }

        unsigned lookup(Key key) const { return slots[index(key)].high >> 62; }

        void store(Key key, bool possible) {
            assert((key.high & key_high_mask) == key.high);
            if (used * 4 >= slots.size() * 3) grow();
            auto& slot = slots[index(key)];
            used += slot.high == 0;
            slot = {key.low, key.high | ((possible ? 2ULL : 1ULL) << 62)};
        }

    private:
        static constexpr std::size_t initial_capacity = 4096;
        // The packed high word uses at most 58 bits, even with factorization.
        // The two highest bits record an empty slot or a known verdict.
        static constexpr std::uint64_t key_high_mask = (1ULL << 62) - 1;
        std::vector<Key> slots = std::vector<Key>(initial_capacity);
        std::size_t used = 0;

        std::size_t index(Key key) const {
            std::uint64_t hash = key.low ^ (key.high * 0x9e3779b97f4a7c15ULL);
            hash = (hash ^ (hash >> 33)) * 0xff51afd7ed558ccdULL;
            const std::size_t mask = slots.size() - 1;
            std::size_t i = (hash ^ (hash >> 33)) & mask;
            while (slots[i].high &&
                   (slots[i].low != key.low || (slots[i].high & key_high_mask) != key.high)) {
                i = (i + 1) & mask;
            }
            return i;
        }

        void grow() {
            auto old = std::move(slots);
            slots.assign(old.size() * 2, {});
            for (const auto& entry : old) {
                if (entry.high) slots[index({entry.low, entry.high & key_high_mask})] = entry;
            }
        }
    };

    int size, limit, nodes = 0;
    bool factor, forbid_contractible;
    Cache cache;

    // Five bits per rank leave room for twelve ranks in the first word.
    // A swap changes only its two fields, and the excess is stored above the second word's ranks.
    static constexpr int packed_boundary = 12;
    static constexpr int packed_high_bits = (Order{}.size() - packed_boundary) * 5;

    static void toggle_rank(Key& order, int index, std::uint64_t difference) {
        if (index < packed_boundary) order.low ^= difference << (5 * index);
        else order.high ^= difference << (5 * (index - packed_boundary));
    }

    Key after_swap(Key order, const Order& wires, int a, int b) const {
        if (!factor) {
            const std::uint64_t difference = wires[a] ^ wires[b];
            toggle_rank(order, a, difference);
            toggle_rank(order, b, difference);
        }
        return order;
    }

    Verdict check(Order order, int excess, const InversionGraph& graph) {
        nodes = 0;
        if (cache.size() > 1000000) {
            cache.clear();
        }
        const int ordinary = std::popcount(graph.needs) / 2 + excess;
        const int remaining = graph.inversion_count(size) - ordinary;
        if (remaining < 0 || remaining % 3) return Verdict::impossible;
        Key packed{};
        if (!factor) {
            for (int i = 0; i < size; ++i) toggle_rank(packed, i, order[i]);
        }
        return sort(order, 0, size, excess, ordinary, remaining / 3, packed);
    }

    Verdict split(Order& wires, int begin, int middle, int end, int excess, int ordinary, int triples) {
        int inversions = 0, mismatches = 0;
        Mask seen = 0;
        for (int i = begin; i < middle; ++i) {
            Mask bit = 1U << wires[i];
            inversions += std::popcount(seen & ~(bit - 1));
            mismatches += (i ^ wires[i]) & 1;
            seen |= bit;
        }
        const int minimum = mismatches / 2;
        const int residue = (inversions - minimum) % 3;
        Verdict result = Verdict::impossible;
        for (int left_excess = residue; left_excess <= excess; left_excess += 3) {
            const int left_ordinary = minimum + left_excess;
            const int left_triples = (inversions - left_ordinary) / 3;
            if (left_ordinary > ordinary || left_ordinary > inversions) break;
            if (left_triples > triples) continue;
            const int right_ordinary = ordinary - left_ordinary;
            const int right_excess = excess - left_excess;
            if (right_ordinary < right_excess) continue;
            const auto left = sort(wires, begin, middle, left_excess, left_ordinary, left_triples);
            if (left == Verdict::impossible) continue;
            const auto right = sort(wires, middle, end, right_excess, right_ordinary, triples - left_triples);
            if (right == Verdict::impossible) continue;
            if (left == Verdict::possible && right == Verdict::possible) return Verdict::possible;
            result = Verdict::budget;
        }
        return result;
    }

    Verdict sort(Order& wires, int begin, int end, int excess, int ordinary, int triples,
                 Key packed = {}, int previous_swap = -1, int forbidden_swap = -1) {
        int first = begin;
        while (first < end && wires[first] == first) {
            ++first;
        }
        if (first == end) {
            return ordinary == 0 && triples == 0 ? Verdict::possible : Verdict::impossible;
        }
        if (factor) {
            begin = first;
            while (end > first && wires[end - 1] == end - 1) --end;
            if (end - begin <= 3) {
                if (forbid_contractible && end - begin == 3 && ordinary == 3) return Verdict::impossible;
                // With at most three wires, the inversion count determines whether
                // the requested operations are all swaps or one triple reversal.
                return Verdict::possible;
            }
        }
        Key key = packed;
        if (factor) {
            const int previous_rank = previous_swap >= begin && previous_swap + 1 < end
                                      ? previous_swap - begin + 1 : 0;
            const int forbidden_rank = forbidden_swap >= begin && forbidden_swap + 1 < end
                                       ? forbidden_swap - begin + 1 : 0;
            key = {0, static_cast<std::uint64_t>(((end - begin) * 256 + excess) * 1024 +
                                                previous_rank * 32 + forbidden_rank)};
            const int boundary = std::min(begin + packed_boundary, end);
            for (int i = begin; i < boundary; ++i) {
                key.low = (key.low << 5) | static_cast<std::uint64_t>(wires[i] - begin);
            }
            for (int i = boundary; i < end; ++i) {
                key.high = (key.high << 5) | static_cast<std::uint64_t>(wires[i] - begin);
            }
        } else {
            key.high |= static_cast<std::uint64_t>(excess) << packed_high_bits;
        }
        if (const unsigned cached = cache.lookup(key)) {
            return cached == 2 ? Verdict::possible : Verdict::impossible;
        }
        if (nodes == limit) {
            return Verdict::budget;
        }
        ++nodes;
        int last = first, largest = wires[first];
        while (largest > last) {
            largest = std::max(largest, wires[++last]);
        }
        if (factor && last + 1 < end) {
            const auto result = split(wires, begin, last + 1, end, excess, ordinary, triples);
            if (result != Verdict::budget) cache.store(key, result == Verdict::possible);
            return result;
        }
        for (int i = first; triples && i + 2 <= last; ++i) {
            if (wires[i] > wires[i + 1] && wires[i + 1] > wires[i + 2]) {
                const Key next = after_swap(packed, wires, i, i + 2);
                std::swap(wires[i], wires[i + 2]);
                Verdict result = sort(wires, begin, end, excess, ordinary, triples - 1, next);
                std::swap(wires[i], wires[i + 2]);
                if (result != Verdict::impossible) {
                    if (result == Verdict::possible) cache.store(key, true);
                    return result;
                }
            }
        }
        for (int i = first; ordinary && i < last; ++i) {
            // A swap spends one unit for each wire it moves to the wrong parity.
            const int cost = 2 - ((i ^ wires[i]) & 1) - (((i + 1) ^ wires[i + 1]) & 1);
            if (wires[i] > wires[i + 1] && cost <= excess && i != forbidden_swap) {
                const Key next = after_swap(packed, wires, i, i + 1);
                std::swap(wires[i], wires[i + 1]);
                // Three consecutive swaps on the same three wires can be contracted.
                const int next_forbidden = previous_swap >= 0 && (i == previous_swap - 1 || i == previous_swap + 1)
                                           ? previous_swap : -1;
                Verdict result = sort(wires, begin, end, excess - cost, ordinary - 1, triples,
                                      next, forbid_contractible ? i : -1, next_forbidden);
                std::swap(wires[i], wires[i + 1]);
                if (result != Verdict::impossible) {
                    if (result == Verdict::possible) cache.store(key, true);
                    return result;
                }
            }
        }
        cache.store(key, false);
        return Verdict::impossible;
    }
};
