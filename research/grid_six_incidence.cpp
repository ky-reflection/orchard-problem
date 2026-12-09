// Test joint pair coverage in the six-diagonal case without a saturated triple.
#include "grid_diagonals.hpp"
#include "grid_incidence_geometry.hpp"
#include "grid_triple_projection.hpp"

#include <bit>
#include <iostream>
#include <string>

constexpr int finite_ordinary = 8;
constexpr int finite_triples = 21;
constexpr int pairs_to_cover = 3 * finite_triples + finite_ordinary;

struct Partial {
    std::array<std::array<Mask, finite>, finite> choices{};
    std::array<Mask, finite> covered{};
    std::array<Mask, finite> ordinary{};
    std::array<int, finite> degree{};
    std::array<Triple, finite_triples> triples{};
    int ordinary_count = 0;
    int triple_count = 0;

    bool open(int a, int b) const {
        return ((covered[a] | ordinary[a]) & (1U << b)) == 0;
    }

    void offer(int a, int b, int c) {
        choices[a][b] |= 1U << c;
        choices[b][a] |= 1U << c;
        choices[a][c] |= 1U << b;
        choices[c][a] |= 1U << b;
        choices[b][c] |= 1U << a;
        choices[c][b] |= 1U << a;
    }

    void remove(int a, int b, int c) {
        choices[a][b] &= ~(1U << c);
        choices[b][a] &= ~(1U << c);
        choices[a][c] &= ~(1U << b);
        choices[c][a] &= ~(1U << b);
        choices[b][c] &= ~(1U << a);
        choices[c][b] &= ~(1U << a);
    }

    void close(int a, int b) {
        for (Mask rest = choices[a][b]; rest != 0; rest &= rest - 1) {
            remove(a, b, std::countr_zero(rest));
        }
    }

    void miss(int a, int b) {
        close(a, b);
        ordinary[a] |= 1U << b;
        ordinary[b] |= 1U << a;
        ++degree[a];
        ++degree[b];
        ++ordinary_count;
    }

    bool take(int a, int b, int c) {
        if (!(choices[a][b] & (1U << c)) || triple_count == static_cast<int>(triples.size())) {
            return false;
        }
        for (auto [x, y] : {Cell{a, b}, Cell{a, c}, Cell{b, c}}) {
            close(x, y);
            covered[x] |= 1U << y;
            covered[y] |= 1U << x;
        }
        triples[triple_count++] = {a, b, c};
        return true;
    }
};

struct Grid {
    std::array<Mask, finite> off_axes{};
    Partial initial;
    Incidences incidence;
    std::vector<Triple> forced;
    int impossible = 0;
    Mask paired = 0;

    explicit Grid(const DiagonalMatchings& search) {
        incidence.add(14, 15, 16);
        for (int a = 0; a < finite; ++a) {
            for (int b = 0; b < a; ++b) {
                const auto [ax, ay] = search.cells[a];
                const auto [bx, by] = search.cells[b];
                if (ax != bx && ay != by) {
                    off_axes[a] |= 1U << b;
                    off_axes[b] |= 1U << a;
                }
                int direction = ax == bx ? 14 : ay == by ? 15 : search.mates[a] == b ? 16 : -1;
                if (direction >= 0) {
                    if (!incidence.add(a, b, direction)) {
                        std::abort();
                    }
                    initial.covered[a] |= 1U << b;
                    initial.covered[b] |= 1U << a;
                }
            }
            if (search.mates[a] < 0) {
                initial.degree[a] = 1;
                incidence.mark_ordinary(a, 16);
            } else {
                paired |= 1U << a;
            }
        }
    }

    void project(const DiagonalMatchings& search, const Projection& projection) {
        for (int a = 0; a < finite; ++a) {
            auto [ax, ay] = search.cells[a];
            for (int b = a + 1; b < finite; ++b) {
                if (!initial.open(a, b)) {
                    continue;
                }
                auto [bx, by] = search.cells[b];
                auto dx = combine(projection.coordinates[bx], 1, projection.coordinates[ax], -1);
                auto dy = combine(projection.coordinates[width + by], 1, projection.coordinates[width + ay], -1);
                for (int c = b + 1; c < finite; ++c) {
                    if (!initial.open(a, c) || !initial.open(b, c)) {
                        continue;
                    }
                    auto [cx, cy] = search.cells[c];
                    auto ex = combine(projection.coordinates[cx], 1, projection.coordinates[ax], -1);
                    auto ey = combine(projection.coordinates[width + cy], 1, projection.coordinates[width + ay], -1);
                    auto status = projection.check({dx, ex, dy, ey});
                    if (status == TripleStatus::impossible) {
                        ++impossible;
                    } else {
                        initial.offer(a, b, c);
                        if (status == TripleStatus::forced) {
                            forced.push_back({a, b, c});
                        }
                    }
                }
            }
        }
    }
};

enum class Result { excluded, model, budget };

struct Choice {
    int a = -1;
    int b = -1;
    bool required = false;
};

struct Search {
    const Grid& grid;
    int limit;
    int nodes = 0;
    int masks = 0;
    int pappus = 0;
    int desargues = 0;
    Mask model_saturated = 0;
    std::array<Triple, finite_triples> model_triples{};

    bool propagate(Partial& partial, Mask saturated, Choice& choice) const {
        for (;;) {
            std::array<int, finite> unresolved{};
            for (int a = 0; a < finite; ++a) {
                unresolved[a] = finite - 1 - std::popcount(partial.covered[a] | partial.ordinary[a]);
            }
            int ordinary_left = finite_ordinary - partial.ordinary_count;
            int pairs_left = pairs_to_cover - 3 * partial.triple_count - partial.ordinary_count;
            if (ordinary_left < 0 || ordinary_left > pairs_left) {
                return false;
            }
            int high = -1;
            bool high_possible = false;
            bool needs_high = std::popcount(saturated) == 6;
            for (int a = 0; a < finite; ++a) {
                int degree = partial.degree[a];
                if (saturated & (1U << a)) {
                    if (degree != 0) {
                        return false;
                    }
                } else {
                    if (degree + unresolved[a] < 2 || degree > 4) {
                        return false;
                    }
                    high_possible |= degree + unresolved[a] >= 4;
                    if (degree > 2) {
                        if (!needs_high || high >= 0) {
                            return false;
                        }
                        high = a;
                    }
                }
            }
            if (needs_high && !high_possible) {
                return false;
            }
            if (pairs_left == 0) {
                choice = {};
                return true;
            }
            std::array<int, finite> cap{};
            for (int a = 0; a < finite; ++a) {
                if (!(saturated & (1U << a))) {
                    cap[a] = needs_high && (high < 0 || high == a) ? 4 : 2;
                }
            }
            bool changed = false;
            int best = finite + 1;
            for (int a = 0; a < finite && !changed; ++a) {
                for (int b = a + 1; b < finite; ++b) {
                    if (!partial.open(a, b)) {
                        continue;
                    }
                    bool required = ordinary_left == 0 || partial.degree[a] == cap[a] || partial.degree[b] == cap[b];
                    int a_min = (saturated & (1U << a)) ? 0 : a == high ? 4 : 2;
                    int b_min = (saturated & (1U << b)) ? 0 : b == high ? 4 : 2;
                    bool missing = ordinary_left == pairs_left || partial.choices[a][b] == 0
                                || partial.degree[a] + unresolved[a] == a_min
                                || partial.degree[b] + unresolved[b] == b_min;
                    if (missing) {
                        if (required) {
                            return false;
                        }
                        partial.miss(a, b);
                        changed = true;
                        break;
                    }
                    int count = std::popcount(partial.choices[a][b]);
                    if (required && count == 1) {
                        if (!partial.take(a, b, std::countr_zero(partial.choices[a][b]))) {
                            return false;
                        }
                        changed = true;
                        break;
                    }
                    int options = count + !required;
                    if (options < best || (options == best && required && !choice.required)) {
                        best = options;
                        choice = {a, b, required};
                    }
                }
            }
            if (!changed) {
                return true;
            }
        }
    }

    Result complete(const Partial& partial, Mask saturated) {
        if (partial.triple_count != finite_triples || partial.ordinary_count != finite_ordinary) {
            std::abort();
        }
        Incidences model = grid.incidence;
        for (auto [a, b, c] : partial.triples) {
            if (!model.add(a, b, c)) {
                std::abort();
            }
        }
        for (int a = 0; a < finite; ++a) {
            for (int b = a + 1; b < finite; ++b) {
                if (partial.ordinary[a] & (1U << b)) {
                    model.mark_ordinary(a, b);
                }
            }
        }
        if (!model.pappus()) {
            ++pappus;
            return Result::excluded;
        }
        if (!model.desargues()) {
            ++desargues;
            return Result::excluded;
        }
        model_saturated = saturated;
        model_triples = partial.triples;
        return Result::model;
    }

    Result visit(Partial partial, Mask saturated) {
        if (nodes == limit) {
            return Result::budget;
        }
        ++nodes;
        Choice choice;
        if (!propagate(partial, saturated, choice)) {
            return Result::excluded;
        }
        auto [a, b, required] = choice;
        if (a < 0) {
            return complete(partial, saturated);
        }
        for (Mask rest = partial.choices[a][b]; rest != 0; rest &= rest - 1) {
            Partial next = partial;
            if (!next.take(a, b, std::countr_zero(rest))) {
                continue;
            }
            if (Result result = visit(next, saturated); result != Result::excluded) {
                return result;
            }
        }
        if (!required) {
            partial.miss(a, b);
            return visit(partial, saturated);
        }
        return Result::excluded;
    }

    Result with_saturated(Mask saturated) {
        ++masks;
        Partial partial = grid.initial;
        for (Mask rest = saturated; rest != 0; rest &= rest - 1) {
            int a = std::countr_zero(rest);
            for (Mask after = rest & (rest - 1); after != 0; after &= after - 1) {
                int b = std::countr_zero(after);
                for (Mask third = partial.choices[a][b] & after & (after - 1); third != 0; third &= third - 1) {
                    partial.remove(a, b, std::countr_zero(third));
                }
            }
        }
        for (auto [a, b, c] : grid.forced) {
            if (!partial.take(a, b, c)) {
                return Result::excluded;
            }
        }
        return visit(partial, saturated);
    }

    Result choose(Mask candidates, Mask saturated, int remaining) {
        if (remaining == 0) {
            return with_saturated(saturated);
        }
        for (; std::popcount(candidates) >= remaining; candidates &= candidates - 1) {
            int a = std::countr_zero(candidates);
            Mask rest = (candidates & (candidates - 1)) & grid.off_axes[a];
            if (Result result = choose(rest, saturated | (1U << a), remaining - 1); result != Result::excluded) {
                return result;
            }
        }
        return Result::excluded;
    }
};

int main(int argc, char** argv) {
    int budget = argc == 2 ? std::stoi(argv[1]) : 1200;
    if (budget <= 0) {
        return 2;
    }
    std::cout << "orbit,impossible_triples,forced_triples,saturated_sets,nodes,pappus,desargues,status,model_saturated,model_triples\n";
    int orbit, count;
    while (std::cin >> orbit >> count) {
        std::vector<int> cycles(count);
        for (int& cycle : cycles) {
            std::cin >> cycle;
        }
        DiagonalMatchings matching{width, grid_cells(cycles)};
        for (int a = 0; a < finite; ++a) {
            std::cin >> matching.mates[a];
        }
        Equations equations{{}, finite};
        for (int a = 0; a < finite; ++a) {
            if (int b = matching.mates[a]; b > a) {
                Row row = matching.difference(a);
                Row other = matching.difference(b);
                for (int i = 0; i < finite; ++i) {
                    row[i] = mod(row[i] - other[i]);
                }
                equations.add(row);
            }
        }
        Grid grid(matching);
        bool accepted = false;
        auto project = [&](const Equations& solved, const auto& coordinates, const auto& diagonals) {
            grid.project(matching, {lift(coordinates, solved.pivot_determinant),
                                   lift(diagonals, solved.pivot_determinant), matching.mates});
            accepted = true;
        };
        matching.check(equations, project);
        if (!accepted) {
            return 2;
        }
        Search search{grid, budget};
        Result result = search.choose(grid.paired, 0, 5);
        if (result == Result::excluded) {
            result = search.choose(grid.paired, 0, 6);
        }
        const char* status = result == Result::excluded ? "excluded" : result == Result::model ? "model" : "budget";
        std::cout << orbit << ',' << grid.impossible << ',' << grid.forced.size() << ',' << search.masks << ','
                  << search.nodes << ',' << search.pappus << ',' << search.desargues << ',' << status << ',';
        if (result == Result::model) {
            std::cout << search.model_saturated << ',';
            for (std::size_t i = 0; i < search.model_triples.size(); ++i) {
                auto triple = search.model_triples[i];
                std::sort(triple.begin(), triple.end());
                auto [a, b, c] = triple;
                std::cout << (i == 0 ? "" : "|") << a << '-' << b << '-' << c;
            }
        } else {
            std::cout << ',';
        }
        std::cout << '\n';
    }
}
