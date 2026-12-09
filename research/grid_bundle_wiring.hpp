#pragma once

#include "grid_wiring_order.hpp"

#include <algorithm>
#include <optional>
#include <span>
#include <unordered_set>
#include <vector>

struct CrossingProfile {
    Mask once = 0, twice = 0;

    int count() const {
        return std::popcount(once) + std::popcount(twice);
    }

    CrossingProfile operator|(CrossingProfile other) const {
        return {once | other.once, twice | other.twice};
    }

    bool fits(CrossingProfile capacity) const {
        return !(once & ~capacity.once) && !(twice & ~capacity.twice);
    }

    CrossingProfile after_reserving(CrossingProfile reserved) const {
        return {once & ~(reserved.twice | (reserved.once & ~twice)), twice & ~reserved.once};
    }
};

class SectorProfiles {
public:
    struct Result {
        std::vector<CrossingProfile> extras;
        bool budget;
    };

    SectorProfiles(int size, int limit) : size(size), limit(limit) {}

    Result collect(Order order, Mask pending, int target,
                   CrossingProfile allowed, CrossingProfile required, const Order* partners = nullptr) {
        int inversions = 0, mismatches = 0;
        Order digits{};
        std::uint64_t code = 0;
        for (int i = 0; i < size; ++i) {
            mismatches += mismatch(i, order[i], pending);
            for (int j = i + 1; j < size; ++j) {
                digits[i] += order[i] > order[j];
            }
            inversions += digits[i];
            code += digits[i] * factorials[size - 1 - i];
        }
        const int ordinary = mismatches / 2 + target;
        const int remaining = inversions - ordinary - std::popcount(pending) / 2;
        if (remaining < 0 || remaining % 3) return {{}, false};
        this->target = target;
        this->allowed = allowed;
        this->required = required;
        this->partners = partners;
        seen.clear();
        profiles.clear();
        exhausted = false;
        visit(order, digits, code, pending, {}, ordinary, remaining / 3);
        Result result{{}, exhausted};
        result.extras.reserve(profiles.size());
        for (std::uint64_t profile : profiles) {
            result.extras.push_back({static_cast<Mask>(profile) & ((1U << size) - 1),
                                     static_cast<Mask>(profile >> size)});
        }
        return result;
    }

private:
    int size, limit;
    int target = 0;
    CrossingProfile allowed, required;
    const Order* partners = nullptr;
    bool exhausted = false;
    std::unordered_set<Key, KeyHash> seen;
    std::unordered_set<std::uint64_t> profiles;

    static constexpr auto factorials = [] {
        std::array<std::uint64_t, Order{}.size()> values{};
        values[0] = 1;
        for (std::size_t i = 1; i < values.size(); ++i) values[i] = i * values[i - 1];
        return values;
    }();

    // A descending pair or triple reversal changes only its own Lehmer digits.
    // At position i, last - i inversions within that block disappear.
    std::uint64_t reverse_block(Order& order, Order& digits, int first, int last, std::uint64_t code) const {
        for (int i = first; i <= last; ++i) {
            code -= digits[i] * factorials[size - 1 - i];
            digits[i] -= last - i;
        }
        std::swap(order[first], order[last]);
        std::swap(digits[first], digits[last]);
        for (int i = first; i <= last; ++i) code += digits[i] * factorials[size - 1 - i];
        return code;
    }

    static void restore_block(Order& order, Order& digits, int first, int last) {
        std::swap(order[first], order[last]);
        std::swap(digits[first], digits[last]);
        for (int i = first; i <= last; ++i) digits[i] += last - i;
    }

    static bool mismatch(int position, int wire, Mask pending) {
        return (position ^ wire ^ (pending >> wire)) & 1;
    }

    // The active positions have at most one adjacent pairing. Skipped wires
    // stay in place, including when they interrupt a run of active positions.
    Mask pair_positions(const Order& order, Mask active, int first, int last) const {
        Mask starts = 0;
        for (int i = first; i <= last; ++i) {
            if (!(active & (1U << order[i]))) continue;
            if (i == last || !(active & (1U << order[i + 1])) || order[i] < order[i + 1]) return 0;
            if (partners && (*partners)[order[i]] != order[i + 1]) return 0;
            starts |= 1U << i;
            ++i;
        }
        return starts;
    }

    bool awaiting_pair(int a, int b, Mask pending) const {
        return partners && (pending & (1U << a)) && (*partners)[a] == b;
    }

    void visit(Order& order, Order& digits, std::uint64_t code, Mask pending,
               CrossingProfile used, int ordinary, int triples) {
        if (exhausted || (!profiles.empty() && required.count() == target)) {
            return;
        }
        int first = 0;
        const Mask outstanding = (required.once & ~used.once) | (required.twice & ~used.twice);
        while (first < size && order[first] == first) {
            const Mask bit = 1U << first;
            if ((pending | outstanding) & bit) return;
            ++first;
        }
        if (first == size) {
            if (!ordinary && !triples && used.count() == target) {
                profiles.insert(used.once | (static_cast<std::uint64_t>(used.twice) << size));
            }
            return;
        }
        // No move crosses a direct-sum cut. A block can be finished
        // independently, including the part of the bundle inside that block.
        int last = first, largest = order[first];
        while (largest > last) {
            largest = std::max(largest, order[++last]);
        }
        const Mask earlier = (1U << first) - 1;
        const Mask active = pending & (((1U << (last + 1)) - 1) ^ earlier);
        if (std::popcount(active) & 1) return;
        if (partners) {
            for (Mask todo = active; todo; todo &= todo - 1) {
                if (!(active & (1U << (*partners)[std::countr_zero(todo)]))) return;
            }
        }
        if ((used | CrossingProfile{allowed.once & ~earlier, allowed.twice & ~earlier}).count() < target) {
            return;
        }
        Key key{code, (static_cast<std::uint64_t>(pending) << (2 * size)) |
                     (static_cast<std::uint64_t>(used.twice) << size) | used.once};
        if (seen.contains(key)) return;
        if (seen.size() == static_cast<std::size_t>(limit)) {
            exhausted = true;
            return;
        }
        seen.insert(key);

        if (active) {
            const Mask starts = pair_positions(order, active, first, last);
            if (starts) {
                auto next = code;
                for (Mask pairs = starts; pairs; pairs &= pairs - 1) {
                    const int i = std::countr_zero(pairs);
                    next = reverse_block(order, digits, i, i + 1, next);
                }
                visit(order, digits, next, pending ^ active, used, ordinary, triples);
                for (Mask pairs = starts; pairs; pairs &= pairs - 1) {
                    const int i = std::countr_zero(pairs);
                    restore_block(order, digits, i, i + 1);
                }
            }
        }
        for (int i = first; triples && i + 2 <= last; ++i) {
            const int a = order[i], b = order[i + 1], c = order[i + 2];
            if (a <= b || b <= c || awaiting_pair(a, b, pending) ||
                awaiting_pair(a, c, pending) || awaiting_pair(b, c, pending)) continue;
            const auto next = reverse_block(order, digits, i, i + 2, code);
            visit(order, digits, next, pending, used, ordinary, triples - 1);
            restore_block(order, digits, i, i + 2);
        }
        for (int i = first; ordinary && i < last; ++i) {
            const int a = order[i], b = order[i + 1];
            if (a < b || awaiting_pair(a, b, pending)) continue;
            // A new effective mismatch adds one to the wire's excess count.
            const bool correct_a = !mismatch(i, a, pending);
            const bool correct_b = !mismatch(i + 1, b, pending);
            const Mask added = (static_cast<Mask>(correct_a) << a) | (static_cast<Mask>(correct_b) << b);
            if (added & used.twice) continue;
            const CrossingProfile next{used.once | added, used.twice | (used.once & added)};
            if (!next.fits(allowed) || (next | required).count() > target) continue;
            const auto next_code = reverse_block(order, digits, i, i + 1, code);
            visit(order, digits, next_code, pending, next, ordinary - 1, triples);
            restore_block(order, digits, i, i + 1);
        }
    }
};

class GridBundleSearch {
public:
    GridBundleSearch(int size, int limit, int ordinary, int skipped, int degree,
                     bool exceptional = false, int minimum_degree_four = 0, bool separate_saturated = false) :
        size(size), ordinary(ordinary), skipped(skipped), degree(degree),
        minimum_degree_four(minimum_degree_four), exceptional(exceptional), separate_saturated(separate_saturated),
        full((1U << size) - 1), profiles(size, limit), other_ranks(full + 1) {
        for (Mask subset = 1; subset <= full; ++subset) {
            const int rank = std::countr_zero(subset);
            other_ranks[subset] = other_ranks[subset & (subset - 1)] |
                                 (1U << reverse_paired_groups(rank, size));
        }
        for (Mask subset = 0; subset <= full; ++subset) {
            if (std::popcount(subset) == skipped) omissions.push_back(subset);
        }
    }

    Verdict check(const Order& a, const Order& b, bool& graph_passed) {
        const InversionGraph ga(a, size), gb(b, size);
        const Verdict first = orient(a, b, ga, gb, graph_passed, omissions, nullptr);
        if (first == Verdict::possible) return first;
        const Verdict second = orient(b, a, gb, ga, graph_passed, omissions, nullptr);
        if (second == Verdict::impossible) return first;
        return second;
    }

    Verdict check_matching(const Order& plain, const Order& bundled, const InversionGraph& gp,
                           const InversionGraph& gb, const Order& partners) {
        Mask omitted = 0;
        for (int i = 0; i < size; ++i) {
            const int rank = bundled[i], partner = partners[rank];
            if (partner < 0) {
                omitted |= 1U << rank;
            } else if (partner >= size || partners[partner] != rank) {
                return Verdict::impossible;
            }
        }
        if (std::popcount(omitted) != skipped) return Verdict::impossible;
        bool passed = false;
        return orient(plain, bundled, gp, gb, passed, std::span(&omitted, 1), &partners);
    }

private:
    struct RequiredProfile {
        CrossingProfile extras;
        Mask exceeds_capacity = 0;
    };

    int size, ordinary, skipped, degree, minimum_degree_four;
    bool exceptional, separate_saturated;
    Mask full;
    SectorProfiles profiles;
    std::vector<Mask> other_ranks, omissions;

    static Mask rank_mask(const Order& order, Mask wires) {
        Mask ranks = 0;
        for (; wires; wires &= wires - 1) {
            ranks |= 1U << order[std::countr_zero(wires)];
        }
        return ranks;
    }

    CrossingProfile translate(CrossingProfile profile) const {
        return {other_ranks[profile.once], other_ranks[profile.twice]};
    }

    RequiredProfile required_profile(const Order& order, const InversionGraph& graph, Mask needed,
                                     bool bundle) const {
        RequiredProfile result{};
        const auto degrees = graph.forced_degrees(size);
        for (int i = 0; i < size; ++i) {
            const Mask wire = 1U << order[i];
            const int bound = std::max(0, degrees[i] - static_cast<int>(bundle));
            const int extra = (bound + 1 - static_cast<int>(bool(needed & wire))) / 2;
            if (extra >= 1) result.extras.once |= wire;
            if (extra >= 2) result.extras.twice |= wire;
            if (extra > 2) result.exceeds_capacity |= wire;
        }
        return result;
    }

    Verdict orient(const Order& plain, const Order& with_bundle, const InversionGraph& gp,
                   const InversionGraph& gb, bool& graph_passed, std::span<const Mask> choices_of_omit,
                   const Order* partners) {
        const int need = std::popcount(gp.needs);
        if (need > ordinary + skipped / 2) return Verdict::impossible;
        std::array<Mask, Order{}.size()> blocks{};
        Mask lower = 0, isolated = 0;
        int maximum = 0, block_count = 0, odd_blocks = 0;
        for (int i = 0; i < size; ++i) {
            maximum = std::max(maximum, with_bundle[i]);
            if (maximum != i) continue;
            const Mask upper = (1U << (i + 1)) - 1;
            const Mask block = upper ^ lower;
            blocks[block_count++] = block;
            if (std::has_single_bit(block)) isolated |= block;
            odd_blocks += std::popcount(block) & 1;
            lower = upper;
        }
        if (odd_blocks > skipped) return Verdict::impossible;

        const Mask needed_p = rank_mask(plain, gp.needs);
        const Mask needed_when_active = full ^ rank_mask(with_bundle, gb.needs);
        const auto p = required_profile(plain, gp, needed_p, false);
        const auto active = required_profile(with_bundle, gb, needed_when_active, true);
        const auto inactive = skipped ? required_profile(with_bundle, gb, full ^ needed_when_active, false)
                                      : RequiredProfile{};
        if (p.exceeds_capacity) return Verdict::impossible;
        Order same_row{};
        if (separate_saturated && degree == 2) {
            for (int i = 0; i < size; ++i) same_row[plain[i]] = plain[i ^ 1];
        }
        const Mask must_skip = isolated | active.exceeds_capacity;
        if (std::popcount(must_skip) > skipped) return Verdict::impossible;
        const int p_inversions = gp.inversion_count(size);
        const int b_inversions = gb.inversion_count(size) - (size - skipped) / 2;
        const int p_base = need / 2;
        if (p_inversions < p_base || b_inversions < 0) return Verdict::impossible;
        const int p_residue = (p_inversions - p_base) % 3;
        const CrossingProfile ordinary_plain_cap = degree == 2 ? CrossingProfile{full & ~needed_p, 0}
                                                                : CrossingProfile{full, full & ~needed_p};
        const CrossingProfile plain_cap = exceptional ? CrossingProfile{full, full} : ordinary_plain_cap;
        std::array<std::optional<SectorProfiles::Result>, Order{}.size() / 3 + 1> plain_by_budget;
        std::optional<bool> plain_matching;
        if (skipped) {
            if (!p.extras.fits(plain_cap)) return Verdict::impossible;
            // Changing which wires are omitted can reduce the minimum on
            // the bundle side only through the omitted wires' parities.
            const int other_minimum = (need >= skipped ? need - skipped : skipped - need) / 2;
            const int maximum = std::min(ordinary - other_minimum, p_inversions) - p_base;
            bool any_plain = false;
            for (int left = p_residue; left <= maximum; left += 3) {
                if (left < p.extras.count() || left > plain_cap.count()) continue;
                if (!left) {
                    plain_matching = gp.ordinary_matching(size);
                    if (!*plain_matching) continue;
                }
                auto& result = plain_by_budget[left / 3];
                graph_passed = true;
                result = profiles.collect(plain, 0, left, plain_cap, p.extras);
                any_plain |= !result->extras.empty() || result->budget;
            }
            if (!any_plain) return Verdict::impossible;
        }
        Verdict verdict = Verdict::impossible;
        for (Mask omit : choices_of_omit) {
            if ((omit & must_skip) != must_skip || (omit & inactive.exceeds_capacity)) continue;
            const Mask pending = full ^ omit;
            const int b_base = std::popcount(needed_when_active ^ omit) / 2;
            const int excess = ordinary - p_base - b_base;
            if (excess < (exceptional ? 2 : minimum_degree_four) || b_base > b_inversions) continue;
            bool valid_blocks = true;
            for (int i = 0; i < block_count; ++i) {
                valid_blocks &= !(std::popcount(blocks[i] & pending) & 1);
            }
            if (!valid_blocks) continue;
            const Mask zero_baseline = pending & ~needed_when_active;
            const CrossingProfile bundle_cap = degree == 2 ? CrossingProfile{zero_baseline, 0}
                                                            : CrossingProfile{full, zero_baseline};
            const CrossingProfile b{
                (active.extras.once & pending) | (inactive.extras.once & omit),
                (active.extras.twice & pending) | (inactive.extras.twice & omit)};
            const int b_residue = (b_inversions - b_base) % 3;
            // In the exceptional case one omitted wire has ordinary degree
            // five. Its baseline is one, so it requires exactly two extras.
            Mask choices = exceptional ? omit : 0;
            do {
                const Mask high = choices & -choices;
                const CrossingProfile cap_b = bundle_cap | CrossingProfile{high, high};
                const CrossingProfile cap_p = translate(cap_b);
                const CrossingProfile allow_p = cap_p.after_reserving(translate(b));
                const CrossingProfile allow_b = cap_b.after_reserving(translate(p.extras));
                if (!p.extras.fits(allow_p) || !b.fits(allow_b)) continue;
                for (int left = p_residue; left <= excess; left += 3) {
                    const int right = excess - left;
                    if (right % 3 != b_residue || left + p_base > p_inversions || right + b_base > b_inversions) {
                        continue;
                    }
                    if (left < p.extras.count() || left > allow_p.count() ||
                        right < b.count() || right > allow_b.count()) {
                        continue;
                    }
                    if (!left) {
                        if (!plain_matching) plain_matching = gp.ordinary_matching(size);
                        if (!*plain_matching) continue;
                    }
                    graph_passed = true;
                    auto& plain_result = plain_by_budget[left / 3];
                    if (!plain_result) {
                        plain_result = profiles.collect(plain, 0, left, skipped ? plain_cap : allow_p, p.extras);
                    }
                    const Verdict current = compatible(*plain_result, plain, with_bundle, pending, right,
                                                       cap_p, allow_p, allow_b, b, other_ranks[high],
                                                       partners, same_row);
                    if (current == Verdict::possible) return current;
                    if (current == Verdict::budget) verdict = current;
                }
            } while (choices && (choices &= choices - 1));
        }
        return verdict;
    }

    Verdict compatible(const SectorProfiles::Result& plain_result, const Order& plain,
                       const Order& with_bundle, Mask pending, int right,
                       CrossingProfile capacity, CrossingProfile allow_p, CrossingProfile allow_b,
                       CrossingProfile require_b, Mask high, const Order* partners, const Order& same_row) {
        const bool bound_saturation = separate_saturated && degree == 2;
        const Mask available = bound_saturation ? other_ranks[allow_b.once] : 0;
        const Mask required = bound_saturation ? other_ranks[require_b.once] : 0;
        const int unassigned = right - std::popcount(required);
        if (!plain_result.budget &&
            std::none_of(plain_result.extras.begin(), plain_result.extras.end(),
                         [&](CrossingProfile p) {
                             if (!p.fits(allow_p)) return false;
                             const Mask potential = capacity.once & ~(p.once | required);
                             return !bound_saturation || can_separate(same_row, potential, available, unassigned);
                         })) {
            return Verdict::impossible;
        }
        const auto bundle_result = profiles.collect(with_bundle, pending, right, allow_b, require_b, partners);
        if (bundle_result.extras.empty() && !bundle_result.budget) return Verdict::impossible;
        for (CrossingProfile bundle_extra : bundle_result.extras) {
            const CrossingProfile translated = translate(bundle_extra);
            const CrossingProfile remaining = capacity.after_reserving(translated);
            for (CrossingProfile plain_extra : plain_result.extras) {
                const Mask doubled = plain_extra.twice | translated.twice | (plain_extra.once & translated.once);
                if ((high & ~doubled) || !plain_extra.fits(remaining)) continue;
                if (minimum_degree_four) {
                    const Mask any_extra = plain_extra.once | translated.once;
                    // A wire used by the bundle with zero baseline degree
                    // needs two extras. All other wires need one, counting
                    // the omitted wires' ordinary line to the point at infinity.
                    const Mask degree_four = (doubled & capacity.twice) | (any_extra & ~capacity.twice);
                    if (std::popcount(degree_four) < minimum_degree_four) continue;
                }
                if (separate_saturated) {
                    // With zero baseline degree a wire can spend one extra
                    // under cap two, or two extras under cap four.
                    const Mask zero_baseline = degree == 2 ? capacity.once : capacity.twice;
                    const Mask saturated = zero_baseline & ~(plain_extra.once | translated.once);
                    if (!separated(plain, saturated)) continue;
                }
                return Verdict::possible;
            }
        }
        if (plain_result.budget || bundle_result.budget) return Verdict::budget;
        return Verdict::impossible;
    }

    bool separated(const Order& entering, Mask saturated) const {
        if ((saturated & (saturated >> 1)) & 0x55555555U) return false;
        for (int i = 0; i < size; i += 2) {
            const Mask pair = (1U << entering[i]) | (1U << entering[i + 1]);
            if ((saturated & pair) == pair) return false;
        }
        return true;
    }

    static Mask neighbors(const Order& same_row, int wire) {
        return (1U << same_row[wire]) | (1U << (wire ^ 1));
    }

    static bool can_separate(const Order& same_row, Mask potential, Mask available, int unassigned) {
        available &= potential;
        if (std::popcount(available) < unassigned) return false;
        Mask optional = available;
        const Mask forced = potential & ~available;
        for (Mask todo = forced; todo; todo &= todo - 1) {
            const Mask adjacent = neighbors(same_row, std::countr_zero(todo));
            if (adjacent & forced) return false;
            optional &= ~adjacent;
        }
        int needed = std::popcount(available) - unassigned;
        // The row and column edges alternate along paths and even cycles.
        // A maximum independent set may include an endpoint, or any
        // vertex of a cycle, so removing it and its neighbors is exact.
        while (needed > 0 && optional) {
            int chosen = std::countr_zero(optional);
            for (Mask todo = optional; todo; todo &= todo - 1) {
                const int candidate = std::countr_zero(todo);
                if (std::popcount(neighbors(same_row, candidate) & optional) < 2) {
                    chosen = candidate;
                    break;
                }
            }
            optional &= ~((1U << chosen) | neighbors(same_row, chosen));
            --needed;
        }
        return needed == 0;
    }
};
