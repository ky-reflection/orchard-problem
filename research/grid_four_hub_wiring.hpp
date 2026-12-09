#pragma once

#include "grid_bundle_wiring.hpp"

class FourHubWiring {
public:
    explicit FourHubWiring(int limit) : profiles(size, limit) {}

    Verdict check(const Order& first, const Order& second, bool& graph_passed) {
        const Sector a(first), b(second);
        const int residue_a = a.graph.ordinary_residue(size), residue_b = b.graph.ordinary_residue(size);
        Verdict outcome = Verdict::impossible;
        for (int left = residue_a; left <= total_excess; left += 3) {
            const int right = total_excess - left;
            if (right % 3 != residue_b || !a.graph.allows_excess(size, left) ||
                !b.graph.allows_excess(size, right)) continue;
            graph_passed = true;
            const bool left_first = left <= right;
            const auto low = profiles.collect(left_first ? first : second, 0, std::min(left, right), capacity, {});
            if (low.extras.empty() && !low.budget) continue;
            const auto high = profiles.collect(left_first ? second : first, 0, std::max(left, right), capacity, {});
            if (high.extras.empty() && !high.budget) continue;
            const auto& l = left_first ? low : high;
            const auto& r = left_first ? high : low;
            for (const auto profile_b : r.extras) {
                Mask translated = 0;
                for (Mask wires = profile_b.once; wires; wires &= wires - 1) {
                    translated |= 1U << reverse_paired_groups(std::countr_zero(wires), size);
                }
                for (const auto profile_a : l.extras) {
                    if (!(profile_a.once & translated) &&
                        has_hub_cycle(a, b, profile_a.once, translated)) return Verdict::possible;
                }
            }
            if (l.budget || r.budget) outcome = Verdict::budget;
        }
        return outcome;
    }

private:
    static constexpr int size = 20, total_excess = 4;
    static constexpr CrossingProfile capacity{(1U << size) - 1, 0};
    SectorProfiles profiles;

    struct Sector {
        InversionGraph graph;
        Order position{};

        explicit Sector(const Order& order) : graph(order, size) {
            for (int i = 0; i < size; ++i) position[order[i]] = i;
        }
    };

    static bool has_hub_cycle(const Sector& a, const Sector& b, Mask left, Mask right) {
        std::array<std::array<int, 4>, 2> position{}, degree{};
        int i = 0;
        for (Mask wires = left | right; wires; wires &= wires - 1, ++i) {
            const int p = std::countr_zero(wires), q = reverse_paired_groups(p, size);
            position[0][i] = a.position[p];
            position[1][i] = b.position[q];
            const Mask wire = 1U << p;
            degree[0][i] = ((p ^ position[0][i]) & 1) + 2 * bool(left & wire);
            degree[1][i] = ((q ^ position[1][i]) & 1) + 2 * bool(right & wire);
        }
        const InversionGraph* graphs[]{&a.graph, &b.graph};
        int direction[4][4]{};
        for (int p = 0; p < 4; ++p) {
            for (int q = p + 1; q < 4; ++q) {
                direction[p][q] = direction[q][p] = -1;
                for (int sector = 0; sector < 2; ++sector) {
                    const int pos_p = position[sector][p], pos_q = position[sector][q];
                    if (!(graphs[sector]->edges[pos_p] & (1U << pos_q)) ||
                        !degree[sector][p] || !degree[sector][q]) continue;
                    if (degree[sector][p] == 1 && degree[sector][q] == 1 && !((pos_p ^ pos_q) & 1)) continue;
                    direction[p][q] = direction[q][p] = sector;
                }
            }
        }
        // Each of the three possible ordinary graphs on the four hubs
        // contains a four-cycle. Its two edges at a hub must fit the
        // ordinary degrees allocated to the sectors.
        constexpr int cycles[][4]{{0, 1, 2, 3}, {0, 1, 3, 2}, {0, 2, 1, 3}};
        for (const auto& cycle : cycles) {
            bool feasible = true;
            for (int j = 0; j < 4; ++j) {
                const int p = cycle[j];
                const int previous = direction[p][cycle[(j + 3) % 4]];
                const int next = direction[p][cycle[(j + 1) % 4]];
                if (previous < 0 || next < 0 || (previous == next && degree[next][p] < 2)) {
                    feasible = false;
                    break;
                }
            }
            if (feasible) return true;
        }
        return false;
    }
};
