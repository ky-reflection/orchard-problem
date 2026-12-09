// Combine a fixed diagonal matching with exact tests of the finite pivot triples.
#include "grid_diagonals.hpp"
#include "grid_triple_projection.hpp"

#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>

bool perfect_matching(unsigned remaining, const std::array<unsigned, finite>& partners) {
    if (remaining == 0) {
        return true;
    }
    int first = std::countr_zero(remaining);
    int degree = std::popcount(remaining & partners[first]);
    for (unsigned choices = remaining & (remaining - 1); choices != 0; choices &= choices - 1) {
        int cell = std::countr_zero(choices);
        int next = std::popcount(remaining & partners[cell]);
        if (next < degree) {
            first = cell;
            degree = next;
        }
    }
    remaining ^= 1U << first;
    for (unsigned choices = remaining & partners[first]; choices != 0; choices &= choices - 1) {
        int mate = std::countr_zero(choices);
        if (perfect_matching(remaining ^ (1U << mate), partners)) {
            return true;
        }
    }
    return false;
}

struct Counts {
    std::uint64_t diagonal_pivot = 0;
    std::uint64_t structural = 0;
    std::uint64_t possible = 0;
    std::uint64_t forced_collision = 0;
    std::uint64_t lost_edges = 0;
};

void test_pivot(const DiagonalMatchings& search, int pivot, const Projection& projection, Counts& counts) {
    int diagonal_mate = search.mates[pivot];
    if (diagonal_mate < 0) {
        return;
    }
    ++counts.diagonal_pivot;
    auto [ox, oy] = search.cells[pivot];
    unsigned remaining = 0;
    for (int i = 0; i < finite; ++i) {
        auto [x, y] = search.cells[i];
        if (i != diagonal_mate && x != ox && y != oy) {
            remaining |= 1U << i;
        }
    }
    std::array<unsigned, finite> structural{};
    for (unsigned tail = remaining; tail != 0; tail &= tail - 1) {
        int a = std::countr_zero(tail);
        auto [ax, ay] = search.cells[a];
        for (unsigned rest = tail & (tail - 1); rest != 0; rest &= rest - 1) {
            int b = std::countr_zero(rest);
            auto [bx, by] = search.cells[b];
            if (ax != bx && ay != by && search.mates[a] != b) {
                structural[a] |= 1U << b;
                structural[b] |= 1U << a;
            }
        }
    }
    if (!perfect_matching(remaining, structural)) {
        return;
    }
    ++counts.structural;
    std::array<Form, finite> relative{};
    for (int i = 0; i < finite; ++i) {
        int origin = i < width ? ox : width + oy;
        relative[i] = combine(projection.coordinates[i], 1, projection.coordinates[origin], -1);
    }
    auto partners = structural;
    unsigned forced = 0;
    for (unsigned tail = remaining; tail != 0; tail &= tail - 1) {
        int a = std::countr_zero(tail);
        auto [ax, ay] = search.cells[a];
        for (unsigned rest = (tail & (tail - 1)) & partners[a]; rest != 0; rest &= rest - 1) {
            int b = std::countr_zero(rest);
            auto [bx, by] = search.cells[b];
            TripleStatus status = projection.check({relative[ax], relative[bx], relative[width + ay], relative[width + by]});
            if (status == TripleStatus::impossible) {
                partners[a] ^= 1U << b;
                partners[b] ^= 1U << a;
                ++counts.lost_edges;
            }
            if (status == TripleStatus::forced) {
                unsigned endpoints = (1U << a) | (1U << b);
                if (forced & endpoints) {
                    ++counts.forced_collision;
                    return;
                }
                forced |= endpoints;
            }
        }
    }
    counts.possible += perfect_matching(remaining ^ forced, partners);
}

int main(int argc, char** argv) {
    const std::vector<std::vector<int>> types{{7}, {2, 5}, {3, 4}, {2, 2, 3}};
    std::cout << "cycles,pivot_cycle,singles,diagonals,pivot_paired,structural,possible,forced_collision,lost_edges\n";
    for (const auto& cycles : types) {
        std::string name;
        std::vector<std::pair<int, int>> pivots;
        int start = 0;
        int previous = 0;
        for (int cycle : cycles) {
            if (cycle != previous) {
                pivots.emplace_back(cycle, 2 * start);
            }
            name += (name.empty() ? "" : "+") + std::to_string(cycle);
            start += cycle;
            previous = cycle;
        }
        if (argc == 2 && name != argv[1]) {
            continue;
        }
        for (int singles : {0, 2}) {
            DiagonalMatchings search{width, grid_cells(cycles)};
            const Equations equations{{}, finite};
            std::vector<Counts> counts(pivots.size());
            std::uint64_t diagonal_count = 0;
            auto accept = [&](const Equations& solved, const auto& coordinates, const auto& differences) {
                ++diagonal_count;
                Projection projection{
                    lift(coordinates, solved.pivot_determinant),
                    lift(differences, solved.pivot_determinant),
                    search.mates,
                };
                for (std::size_t i = 0; i < pivots.size(); ++i) {
                    int pivot = pivots[i].second;
                    Counts& count = counts[i];
                    auto before = count.structural - count.possible;
                    test_pivot(search, pivot, projection, count);
                    if (count.structural - count.possible > before) {
                        std::cerr << name << ',' << pivot << ',' << singles;
                        for (int cell = 0; cell < finite; ++cell) {
                            std::cerr << ',' << search.mates[cell];
                        }
                        std::cerr << '\n';
                    }
                }
            };
            search.visit((1U << finite) - 1, singles, equations, accept);
            for (std::size_t i = 0; i < pivots.size(); ++i) {
                const Counts& c = counts[i];
                std::cout << name << ',' << pivots[i].first << ',' << singles << ',' << diagonal_count
                          << ',' << c.diagonal_pivot << ',' << c.structural << ',' << c.possible
                          << ',' << c.forced_collision << ',' << c.lost_edges << std::endl;
            }
        }
    }
}
