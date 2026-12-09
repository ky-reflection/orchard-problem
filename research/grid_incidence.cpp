// Incidence-only certificates on normalized 17-point orchard grids.
#include "grid_linear.hpp"
#include "grid_incidence_geometry.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <unordered_set>

constexpr int finite = 14;

struct CubicRules {
    std::vector<unsigned> marks = std::vector<unsigned>(1U << vertices);
    unsigned stamp = 0;

    std::vector<Mask> rules_for(const Incidences& data) {
        stamp += 2;
        std::vector<Mask> rules;
        for (int a = 0; a < data.count; ++a) {
            for (int b = 0; b < a; ++b) {
                Mask two = data.masks[a] | data.masks[b];
                if (std::popcount(two) != 6) {
                    continue;
                }
                for (int c = 0; c < b; ++c) {
                    if (data.masks[c] & two) {
                        continue;
                    }
                    Mask nine = two | data.masks[c];
                    if (marks[nine] < stamp) {
                        marks[nine] = stamp;
                    } else if (marks[nine] == stamp) {
                        marks[nine] = stamp + 1;
                        rules.push_back(nine);
                    }
                }
            }
        }
        return rules;
    }
};

bool reduces_to_nine(Mask present, const std::vector<Mask>& rules, std::unordered_set<Mask>& dead) {
    int excess = std::popcount(present) - 9;
    if (excess <= 0) {
        return true;
    }
    if (dead.contains(present)) {
        return false;
    }
    Mask removable = 0;
    int count = 0;
    for (Mask rule : rules) {
        if ((rule & present) == rule) {
            ++count;
            removable |= rule;
        }
    }
    if (count >= excess && std::popcount(removable) >= excess) {
        for (; removable != 0; removable &= removable - 1) {
            Mask bit = removable & -removable;
            if (reduces_to_nine(present ^ bit, rules, dead)) {
                return true;
            }
        }
    }
    dead.insert(present);
    return false;
}

Incidences base(const std::vector<Cell>& cells, const std::array<int, finite>& mates) {
    Incidences data;
    data.add(14, 15, 16);
    for (int i = 0; i < finite; ++i) {
        for (int j = 0; j < i; ++j) {
            if (cells[i].first == cells[j].first && !data.add(14, i, j)) {
                std::abort();
            }
            if (cells[i].second == cells[j].second && !data.add(15, i, j)) {
                std::abort();
            }
        }
        if (mates[i] >= 0 && mates[i] < i && !data.add(16, i, mates[i])) {
            std::abort();
        }
        if (mates[i] < 0) {
            data.mark_ordinary(16, i);
        }
    }
    return data;
}

bool close_projective(Incidences& data) {
    int previous;
    do {
        previous = data.count;
        if (!data.pappus() || !data.desargues()) {
            return false;
        }
    } while (previous != data.count);
    return true;
}

void write_cut(int orbit, const std::vector<Triple>& premises, const Triple* conclusion) {
    auto write_triple = [](Triple points) {
        std::sort(points.begin(), points.end());
        std::cout << points[0] << '-' << points[1] << '-' << points[2];
    };
    std::cout << orbit << ',';
    for (std::size_t i = 0; i < premises.size(); ++i) {
        if (i != 0) {
            std::cout << '|';
        }
        write_triple(premises[i]);
    }
    std::cout << ',';
    if (conclusion) {
        write_triple(*conclusion);
    }
    std::cout << '\n';
}

void projective_cuts(int orbit, Incidences initial) {
    int fixed = initial.count;
    if (!close_projective(initial)) {
        write_cut(orbit, {}, nullptr);
        return;
    }
    for (int i = fixed; i < initial.count; ++i) {
        write_cut(orbit, {}, &initial.triples[i]);
    }

    std::vector<Triple> candidates;
    std::vector<Incidences> singletons;
    for (int a = 0; a < finite; ++a) {
        for (int b = a + 1; b < finite; ++b) {
            for (int c = b + 1; c < finite; ++c) {
                Incidences current = initial;
                if (initial.third[a][b] || !current.add(a, b, c)) {
                    continue;
                }
                Triple triple{a, b, c};
                if (!close_projective(current)) {
                    write_cut(orbit, {triple}, nullptr);
                    continue;
                }
                for (int i = initial.count + 1; i < current.count; ++i) {
                    write_cut(orbit, {triple}, &current.triples[i]);
                }
                candidates.push_back(triple);
                singletons.push_back(current);
            }
        }
    }
    for (std::size_t i = 0; i < candidates.size(); ++i) {
        for (std::size_t j = 0; j < i; ++j) {
            auto [a, b, c] = candidates[i];
            auto [x, y, z] = candidates[j];
            Mask first = (1U << a) | (1U << b) | (1U << c);
            Mask second = (1U << x) | (1U << y) | (1U << z);
            if (std::popcount(first & second) >= 2 || singletons[i].third[x][y] == z + 1) {
                continue;
            }
            Incidences current = singletons[i];
            std::vector<Triple> premises{candidates[i], candidates[j]};
            if (!current.add(x, y, z) || !close_projective(current)) {
                write_cut(orbit, premises, nullptr);
                continue;
            }
            for (int k = singletons[i].count + 1; k < current.count; ++k) {
                auto [u, v, w] = current.triples[k];
                if (singletons[j].third[u][v] != w + 1) {
                    write_cut(orbit, premises, &current.triples[k]);
                }
            }
        }
    }
}

struct Branches {
    int orbit;
    int pivot;
    const std::vector<Cell>& cells;
    const std::array<int, finite>& mates;
    bool detailed;
    CubicRules& cubic;
    int branch = 0;
    int contradictions = 0;
    int forced_cubic = 0;
    int changed = 0;

    void check(Incidences data) {
        const char* status = "open";
        int initial = data.count;
        if (!data.pappus()) {
            status = "pappus";
            ++contradictions;
        } else {
            changed += data.count > initial;
            auto rules = cubic.rules_for(data);
            std::unordered_set<Mask> dead;
            if (reduces_to_nine(full, rules, dead)) {
                status = "cubic";
                ++forced_cubic;
            }
        }
        if (detailed) {
            std::cout << orbit << ',' << pivot << ',' << branch << ',' << status << ',' << data.count << ',';
            for (int i = initial; i < data.count; ++i) {
                auto [a, b, c] = data.triples[i];
                std::cout << (i == initial ? "" : "|") << a << '-' << b << '-' << c;
            }
            std::cout << '\n';
        }
        ++branch;
    }

    void visit(Mask remaining, const Incidences& data) {
        if (remaining == 0) {
            check(data);
            return;
        }
        int a = std::countr_zero(remaining);
        remaining ^= 1U << a;
        for (Mask choices = remaining; choices != 0; choices &= choices - 1) {
            int b = std::countr_zero(choices);
            if (mates[a] == b || cells[a].first == cells[b].first || cells[a].second == cells[b].second) {
                continue;
            }
            auto next = data;
            if (!next.add(pivot, a, b)) {
                std::abort();
            }
            visit(remaining ^ (1U << b), next);
        }
    }
};

int main(int argc, char** argv) {
    if (argc == 2 && std::string_view(argv[1]) == "--cuts") {
        std::cout << "orbit,premises,conclusion\n";
        int orbit, count;
        while (std::cin >> orbit >> count) {
            std::vector<int> cycles(count);
            for (int& cycle : cycles) {
                std::cin >> cycle;
            }
            std::array<int, finite> mates{};
            for (int& mate : mates) {
                std::cin >> mate;
            }
            projective_cuts(orbit, base(grid_cells(cycles), mates));
        }
        return 0;
    }
    bool detailed = argc == 2 && std::string_view(argv[1]) == "--branches";
    if (detailed) {
        std::cout << "orbit,pivot,branch,status,triples,added\n";
    } else {
        std::cout << "orbit,pivot,branches,pappus,cubic,additional_triples\n";
    }
    CubicRules cubic;
    int orbit, pivot, count;
    while (std::cin >> orbit >> pivot >> count) {
        std::vector<int> cycles(count);
        for (int& cycle : cycles) {
            std::cin >> cycle;
        }
        std::array<int, finite> mates{};
        for (int& mate : mates) {
            std::cin >> mate;
        }
        auto cells = grid_cells(cycles);
        Mask available = 0;
        auto [x, y] = cells[pivot];
        for (int i = 0; i < finite; ++i) {
            if (i != mates[pivot] && cells[i].first != x && cells[i].second != y) {
                available |= 1U << i;
            }
        }
        Branches search{orbit, pivot, cells, mates, detailed, cubic};
        search.visit(available, base(cells, mates));
        if (!detailed) {
            std::cout << orbit << ',' << pivot << ',' << search.branch << ',' << search.contradictions << ','
                      << search.forced_cubic << ',' << search.changed << std::endl;
        }
    }
}
