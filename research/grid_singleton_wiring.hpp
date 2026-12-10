#pragma once

#include "grid_bundle_wiring.hpp"

#include <fstream>
#include <sstream>
#include <stdexcept>

// Reversing the axis groups preserves the order inside each doubled group.
inline int reverse_singleton_groups(int rank, int singleton, int size) {
    if (rank == singleton) return size - 1 - singleton;
    const int offset = rank > singleton;
    const int within = (rank - offset) & 1;
    return size - 2 - rank + 2 * within;
}

struct SingletonDegrees {
    int hub, omitted_two, omitted_four, active_three, active_five;
    bool operator==(const SingletonDegrees&) const = default;
};

inline std::vector<SingletonDegrees> singleton_signatures(const char* path, int skipped) {
    std::ifstream stream(path);
    std::vector<SingletonDegrees> signatures;
    for (std::string line; std::getline(stream, line);) {
        std::replace(line.begin(), line.end(), ',', ' ');
        std::istringstream row(line);
        SingletonDegrees degrees{};
        int count;
        if (!(row >> count >> degrees.hub >> degrees.omitted_two >> degrees.omitted_four
                  >> degrees.active_three >> degrees.active_five)) return {};
        if (count == skipped) signatures.push_back(degrees);
    }
    return signatures;
}

inline std::vector<SingletonDegrees> singleton_22_signatures() {
    // Every paired wire has one ordinary incidence. The hub has none
    // only when it is the point omitted from the third direction.
    return {{0, 0, 0, 0, 0}, {1, 0, 0, 0, 0}};
}

class SingletonBundleSearch {
public:
    SingletonBundleSearch(int size, int limit, int skipped, int ordinary, std::vector<SingletonDegrees> signatures)
        : size(size), ordinary(ordinary), skipped(skipped), full((1U << size) - 1),
          signatures(std::move(signatures)), profiles(size, limit) {
        degree_seven_hub = std::any_of(this->signatures.begin(), this->signatures.end(),
                                       [](const SingletonDegrees& degrees) { return degrees.hub > 5; });
        for (int singleton = 0; singleton < size; singleton += 2) {
            auto& ranks = opposite_ranks[singleton / 2];
            ranks.resize(full + 1);
            for (Mask mask = 1; mask <= full; ++mask) {
                const int rank = std::countr_zero(mask);
                ranks[mask] = ranks[mask & (mask - 1)] | (1U << reverse_singleton_groups(rank, singleton, size));
            }
        }
        for (Mask mask = 0; mask <= full; ++mask) {
            if (std::popcount(mask) == skipped) omissions.push_back(mask);
        }
    }

    Verdict check(const Order& a, const Order& b, int hub_a, bool& graph_passed,
                  const Order* partners_in_a = nullptr, const Order* partners_in_b = nullptr) {
        const int hub_b = size - 1 - hub_a;
        const InversionGraph ga(a, size), gb(b, size);
        if (partners_in_b) return orient(a, b, ga, gb, hub_b, graph_passed, partners_in_b);
        const auto first = orient(b, a, gb, ga, hub_a, graph_passed, partners_in_a);
        if (partners_in_a || first == Verdict::possible) return first;
        const auto second = orient(a, b, ga, gb, hub_b, graph_passed, nullptr);
        return second == Verdict::impossible ? first : second;
    }

private:
    struct Required {
        CrossingProfile extra;
        Mask impossible = 0;
    };

    int size, ordinary, skipped;
    Mask full;
    bool degree_seven_hub;
    std::vector<SingletonDegrees> signatures;
    SectorProfiles profiles;
    std::array<std::vector<Mask>, (Order{}.size() + 1) / 2> opposite_ranks;
    std::vector<Mask> omissions;

    static Mask wire_mask(const Order& order, Mask positions) {
        Mask wires = 0;
        for (; positions; positions &= positions - 1) wires |= 1U << order[std::countr_zero(positions)];
        return wires;
    }

    Required required(const Order& order, const Order& forced, Mask needed, bool bundled) const {
        Required result{};
        for (int i = 0; i < size; ++i) {
            const Mask bit = 1U << order[i];
            const int bound = std::max(0, forced[i] - static_cast<int>(bundled));
            const int extra = (bound + 1 - static_cast<int>(bool(needed & bit))) / 2;
            if (extra >= 1) result.extra.once |= bit;
            if (extra >= 2) result.extra.twice |= bit;
            if (extra > 2) result.impossible |= bit;
        }
        return result;
    }

    bool matches(CrossingProfile plain, CrossingProfile bundled, Mask omit, Mask needed, Mask hub) const {
        const Mask once = plain.once | bundled.once;
        const Mask twice = plain.twice | bundled.twice | (plain.once & bundled.once);
        const Mask thrice = (plain.once & bundled.twice) | (plain.twice & bundled.once);
        const Mask at_least_two = omit & (needed | once);
        const Mask at_least_four = omit & ((needed & once) | twice);
        const Mask at_least_six = omit & ((needed & twice) | thrice);
        const SingletonDegrees signature{
            (hub & omit ? 2 * bool(hub & needed) : 1) +
                2 * (bool(hub & once) + bool(hub & twice) + bool(hub & thrice)),
            std::popcount(at_least_two & ~at_least_four), std::popcount(at_least_four & ~at_least_six),
            std::popcount((full ^ omit) & once & ~twice), std::popcount((full ^ omit) & twice & ~thrice)};
        return std::find(signatures.begin(), signatures.end(), signature) != signatures.end();
    }

    static CrossingProfile remaining_capacity(CrossingProfile capacity, CrossingProfile reserved, Mask high) {
        auto remaining = capacity.after_reserving(reserved);
        // A degree-seven hub may spend three extras across both sectors,
        // but the choice of axes leaves at most two extras in either one.
        remaining.once |= high;
        remaining.twice |= high & ~reserved.twice;
        return remaining;
    }

    Verdict orient(const Order& plain, const Order& bundled, const InversionGraph& gp, const InversionGraph& gb,
                   int hub, bool& graph_passed, const Order* partners) {
        const auto& to_plain = opposite_ranks[hub / 2];
        const auto& to_bundle = opposite_ranks[(size - 1 - hub) / 2];
        const Mask high = degree_seven_hub ? 1U << hub : 0;
        const Mask mismatch = wire_mask(bundled, gb.needs);
        const Mask p_needed = wire_mask(plain, gp.needs);
        if (to_plain[mismatch] != p_needed) throw std::invalid_argument("Inconsistent singleton rank orders");
        const int pairs = (size - skipped) / 2;
        const int p_base = std::popcount(mismatch) / 2;
        const int p_inversions = gp.inversion_count(size), b_inversions = gb.inversion_count(size) - pairs;
        if (p_inversions < p_base || b_inversions < 0 || ordinary < pairs) return Verdict::impossible;
        const int p_residue = (p_inversions - p_base) % 3;
        if (ordinary == pairs && p_residue) return Verdict::impossible;

        Inversions blocks{};
        int block_count = 0, odd_blocks = 0, max_rank = 0;
        Mask before = 0;
        for (int i = 0; i < size; ++i) {
            max_rank = std::max(max_rank, bundled[i]);
            if (max_rank != i) continue;
            const Mask through = (1U << (i + 1)) - 1;
            const Mask block = through ^ before;
            blocks[block_count++] = block;
            odd_blocks += std::popcount(block) & 1;
            before = through;
        }
        if (odd_blocks > skipped) return Verdict::impossible;

        const auto p_required = required(plain, gp.forced_degrees(size), p_needed, false);
        const CrossingProfile p_cap = ordinary == pairs ? CrossingProfile{}
                                                        : CrossingProfile{full, skipped == 3 ? Mask{} : full};
        if (p_required.impossible || !p_required.extra.fits(p_cap)) return Verdict::impossible;
        std::array<std::optional<SectorProfiles::Result>, Order{}.size() / 3 + 1> plain_profiles;
        Mask possible_plain = 0;
        for (int left = p_residue; left <= std::min(ordinary - pairs, p_inversions - p_base); left += 3) {
            if (left < p_required.extra.count() || (!left && !gp.ordinary_matching(size))) continue;
            possible_plain |= 1U << left;
        }
        if (!possible_plain) return Verdict::impossible;
        graph_passed = true;

        const auto b_forced = gb.forced_degrees(size);
        const auto active = required(bundled, b_forced, full ^ mismatch, true);
        const auto inactive = required(bundled, b_forced, mismatch, false);
        Mask fixed_omit = 0;
        if (partners) {
            for (int i = 0; i < size; ++i) if ((*partners)[i] < 0) fixed_omit |= 1U << i;
            if (std::popcount(fixed_omit) != skipped) return Verdict::impossible;
        }
        const std::span<const Mask> choices = partners ? std::span(&fixed_omit, 1) : std::span<const Mask>(omissions);
        Verdict verdict = Verdict::impossible;
        for (Mask omit : choices) {
            const Mask pending = full ^ omit;
            const int excess = ordinary - pairs - std::popcount(omit & mismatch);
            const int b_base = pairs + std::popcount(omit & mismatch) - p_base;
            if (excess < 0 || b_base > b_inversions || (active.impossible & pending) || (inactive.impossible & omit)) continue;
            if (std::any_of(blocks.begin(), blocks.begin() + block_count,
                            [&](Mask block) { return std::popcount(block & pending) & 1; })) continue;

            const CrossingProfile b_capacity = skipped == 3 ? CrossingProfile{full & ~(omit & mismatch), 0}
                                                            : CrossingProfile{full, (full & ~(omit & mismatch)) | high};
            const CrossingProfile b_required{(active.extra.once & pending) | (inactive.extra.once & omit),
                                             (active.extra.twice & pending) | (inactive.extra.twice & omit)};
            const CrossingProfile reserved{to_bundle[p_required.extra.once], to_bundle[p_required.extra.twice]};
            const auto allowed_b = remaining_capacity(b_capacity, reserved, high);
            if (!reserved.fits(b_capacity) || !b_required.fits(allowed_b)) continue;
            const auto allowed_p = remaining_capacity(b_capacity, b_required, high);
            const int b_residue = (b_inversions - b_base) % 3;
            for (int left = p_residue; left <= excess; left += 3) {
                const int right = excess - left;
                if (right % 3 != b_residue || right < b_required.count() || right > allowed_b.count()) continue;
                if (!(possible_plain & (1U << left))) continue;
                // A plain sector is only needed once a bundled budget can use it.
                auto& pr = plain_profiles[left / 3];
                if (!pr) pr = profiles.collect(plain, 0, left, p_cap, p_required.extra);
                if (pr->extras.empty() && !pr->budget) continue;
                std::vector<CrossingProfile> usable;
                for (auto extra : pr->extras) {
                    const CrossingProfile translated{to_bundle[extra.once], to_bundle[extra.twice]};
                    if (translated.fits(allowed_p)) usable.push_back(translated);
                }
                if (usable.empty() && !pr->budget) continue;
                const auto br = profiles.collect(bundled, pending, right, allowed_b, b_required, partners);
                if (br.extras.empty() && !br.budget) continue;
                for (auto b_extra : br.extras) {
                    const auto remaining = remaining_capacity(b_capacity, b_extra, high);
                    for (auto p_extra : usable) {
                        if (p_extra.fits(remaining) && matches(p_extra, b_extra, omit, mismatch, 1U << hub)) {
                            return Verdict::possible;
                        }
                    }
                }
                if (pr->budget || br.budget) verdict = Verdict::budget;
            }
        }
        return verdict;
    }
};
