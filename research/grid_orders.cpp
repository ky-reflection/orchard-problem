// Necessary ordinary-degree bounds from the two coordinate orders.
#include "grid_diagonals.hpp"
#include "grid_bundle_wiring.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <numeric>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_set>

constexpr int width = 7;
constexpr int finite = 2 * width;
constexpr int diagonal_infinity = finite;
constexpr unsigned finite_mask = (1U << finite) - 1;
using Permutation = std::array<int, width>;
using Neighbors = std::array<unsigned, finite + 1>;
using CellRanks = std::array<int, finite>;
using MateKey = std::uint64_t;
using CellPermutation = std::array<int, finite>;

Permutation identity() {
    Permutation p{};
    std::iota(p.begin(), p.end(), 0);
    return p;
}

std::array<int, width> column_pairs(const std::vector<Cell>& cells, const Permutation& x_image) {
    std::array<unsigned, width> pairs{};
    for (auto [x, y] : cells) {
        pairs[y] |= 1U << x_image[x];
    }
    std::array<int, width> multiset{};
    std::copy(pairs.begin(), pairs.end(), multiset.begin());
    std::sort(multiset.begin(), multiset.end());
    return multiset;
}

std::vector<Permutation> x_automorphisms(const std::vector<Cell>& cells) {
    std::vector<Permutation> result;
    auto p = identity();
    auto original = column_pairs(cells, p);
    do {
        if (column_pairs(cells, p) == original) {
            result.push_back(p);
        }
    } while (std::next_permutation(p.begin(), p.end()));
    return result;
}

bool representative(const Permutation& order, const std::vector<Permutation>& automorphisms) {
    for (const auto& image : automorphisms) {
        Permutation transformed{};
        std::transform(order.begin(), order.end(), transformed.begin(), [&](int x) { return image[x]; });
        if (transformed < order) {
            return false;
        }
    }
    return true;
}

struct Geometry {
    Neighbors inc_before{};
    Neighbors inc_after{};
    Neighbors dec_before{};
    Neighbors dec_after{};
    Neighbors off_axes{};
    Neighbors ordinary_inc{};
    Neighbors ordinary_dec{};

    Geometry(const CellRanks& x, const CellRanks& y) {
        for (int a = 0; a < finite; ++a) {
            for (int b = a + 1; b < finite; ++b) {
                if (x[a] == x[b] || y[a] == y[b]) {
                    continue;
                }
                int left = x[a] < x[b] ? a : b;
                int right = left == a ? b : a;
                off_axes[a] |= 1U << b;
                off_axes[b] |= 1U << a;
                if (y[left] < y[right]) {
                    inc_after[left] |= 1U << right;
                    inc_before[right] |= 1U << left;
                } else {
                    dec_after[left] |= 1U << right;
                    dec_before[right] |= 1U << left;
                }
            }
        }
        count_unsupported(inc_before, inc_after, ordinary_inc);
        count_unsupported(dec_before, dec_after, ordinary_dec);
    }

    static void count_unsupported(const Neighbors& before, const Neighbors& after, Neighbors& unsupported) {
        for (int a = 0; a < finite; ++a) {
            if (before[a] != 0) {
                continue;
            }
            for (unsigned choices = after[a]; choices != 0; choices &= choices - 1) {
                int b = std::countr_zero(choices);
                if (after[b] == 0 && (after[a] & before[b]) == 0) {
                    unsupported[a] |= 1U << b;
                    unsupported[b] |= 1U << a;
                }
            }
        }
    }

    int degree_bound() const {
        int sum = 0;
        for (int a = 0; a < finite; ++a) {
            int bound = std::popcount(ordinary_dec[a]) + std::popcount(ordinary_inc[a]);
            if (ordinary_inc[a] != 0) {
                --bound;
            } else if ((inc_before[a] | inc_after[a]) == 0) {
                ++bound;
            }
            sum += bound + (bound % 2);
        }
        return sum / 2;
    }
};

int maximum_matching(unsigned remaining, const Neighbors& adjacency) {
    if (remaining == 0) {
        return 0;
    }
    int vertex = std::countr_zero(remaining);
    remaining ^= 1U << vertex;
    unsigned choices = remaining & adjacency[vertex];
    if (choices == 0) {
        return maximum_matching(remaining, adjacency);
    }
    int bound = (std::popcount(remaining) + 1) / 2;
    int best = 0;
    for (; choices != 0; choices &= choices - 1) {
        int other = std::countr_zero(choices);
        best = std::max(best, 1 + maximum_matching(remaining ^ (1U << other), adjacency));
        if (best == bound) {
            return best;
        }
    }
    return std::max(best, maximum_matching(remaining, adjacency));
}

Neighbors local_neighbors(const Geometry& geometry, int a) {
    Neighbors adjacency{};
    unsigned infinity_bit = 1U << diagonal_infinity;
    adjacency[diagonal_infinity] = geometry.inc_before[a] | geometry.inc_after[a];
    for (unsigned rest = geometry.off_axes[a]; rest != 0; rest &= rest - 1) {
        int b = std::countr_zero(rest);
        if (geometry.inc_before[a] & (1U << b)) {
            adjacency[b] = geometry.inc_before[b] | (geometry.inc_before[a] & geometry.inc_after[b])
                         | geometry.inc_after[a] | infinity_bit;
        } else if (geometry.inc_after[a] & (1U << b)) {
            adjacency[b] = geometry.inc_before[a] | (geometry.inc_after[a] & geometry.inc_before[b])
                         | geometry.inc_after[b] | infinity_bit;
        } else if (geometry.dec_before[a] & (1U << b)) {
            adjacency[b] = geometry.dec_before[b] | (geometry.dec_before[a] & geometry.dec_after[b])
                         | geometry.dec_after[a];
        } else {
            adjacency[b] = geometry.dec_before[a] | (geometry.dec_after[a] & geometry.dec_before[b])
                         | geometry.dec_after[b];
        }
    }
    return adjacency;
}

int angle_bound(const Geometry& geometry, int limit) {
    int sum = 0;
    unsigned infinity_bit = 1U << diagonal_infinity;
    for (int a = 0; a < finite && sum <= 2 * limit; ++a) {
        const unsigned vertices = geometry.off_axes[a] | infinity_bit;
        sum += std::popcount(vertices) - 2 * maximum_matching(vertices, local_neighbors(geometry, a));
    }
    return sum / 2;
}

MateKey key_of(const std::array<int, max_variables>& mates) {
    MateKey key = 0;
    for (int i = 0; i < finite; ++i) {
        key |= static_cast<MateKey>(mates[i] + 1) << (4 * i);
    }
    return key;
}

std::vector<CellPermutation> cell_automorphisms(const std::vector<Cell>& cells) {
    std::array<unsigned, width> original{};
    std::array<std::array<int, width>, width> index{};
    for (int i = 0; i < finite; ++i) {
        auto [x, y] = cells[i];
        original[y] |= 1U << x;
        index[x][y] = i;
    }
    std::vector<CellPermutation> result;
    for (const auto& x : x_automorphisms(cells)) {
        std::array<unsigned, width> transformed{};
        for (auto [column, row] : cells) {
            transformed[row] |= 1U << x[column];
        }
        auto y = identity();
        do {
            bool compatible = true;
            for (int row = 0; row < width; ++row) {
                compatible &= transformed[row] == original[y[row]];
            }
            if (compatible) {
                CellPermutation image{};
                for (int i = 0; i < finite; ++i) {
                    auto [column, row] = cells[i];
                    image[i] = index[x[column]][y[row]];
                }
                result.push_back(image);
            }
        } while (std::next_permutation(y.begin(), y.end()));
    }
    return result;
}

struct Census {
    const std::vector<CellPermutation> automorphisms;
    std::array<std::unordered_set<MateKey>, 2> linear;
    std::array<std::array<std::unordered_set<MateKey>, 2>, 2> reached;
    std::uint64_t checked = 0;
    std::uint64_t checked_wiring = 0, undecided_wiring = 0;
    std::ostream* retained_wirings = nullptr;
    std::string order_index;
    bool reflected = false;
    const bool quadratic;
    const bool no_saturated_triple;
    const bool six_41;
    const int ordinary_degree_cap;

    Census(const std::vector<Cell>& cells, bool quadratic, bool no_saturated_triple, bool six_41,
           int ordinary_degree_cap = 10)
        : automorphisms(cell_automorphisms(cells)), quadratic(quadratic),
          no_saturated_triple(no_saturated_triple), six_41(six_41), ordinary_degree_cap(ordinary_degree_cap) {
        for (int singles = no_saturated_triple ? 2 : 0; singles <= 2; singles += 2) {
            DiagonalMatchings search{width, cells};
            auto accept = [&](const auto&, const auto&, const auto&) {
                linear[singles / 2].insert(key_of(search.mates));
            };
            search.visit(finite_mask, singles, Equations{{}, finite}, accept);
        }
    }

    void mark(const std::array<int, max_variables>& mates, int single_index, int score_index) {
        for (const auto& image : automorphisms) {
            std::array<int, max_variables> relabeled{};
            for (int i = 0; i < finite; ++i) {
                relabeled[image[i]] = mates[i] < 0 ? -1 : image[mates[i]];
            }
            reached[single_index][score_index].insert(key_of(relabeled));
        }
    }

    void record_wiring(const std::array<int, max_variables>& mates, Verdict result) const {
        if (!retained_wirings) return;
        auto& stream = *retained_wirings;
        stream << order_index << ',' << reflected << ',' << (result == Verdict::possible ? "possible" : "budget");
        for (int i = 0; i < finite; ++i) stream << ',' << mates[i];
        stream << '\n';
    }

    void export_exclusions(std::ostream& stream, const std::string& name) const {
        for (int index = 0; index < 2; ++index) {
            std::vector<MateKey> exclusions;
            for (MateKey key : linear[index]) {
                if (!reached[index][six_41 ? 1 : 0].contains(key)) {
                    exclusions.push_back(key);
                }
            }
            std::sort(exclusions.begin(), exclusions.end());
            for (MateKey key : exclusions) {
                stream << name << ',' << index * 2 << ','
                       << (!six_41 && (no_saturated_triple || reached[index][1].contains(key)));
                for (int i = 0; i < finite; ++i) {
                    stream << ',' << (static_cast<int>((key >> (4 * i)) & 15) - 1);
                }
                stream << '\n';
            }
        }
    }
};

struct Interval {
    unsigned x;
    unsigned y;
};

bool includes(unsigned outer, unsigned inner) {
    return (outer & inner) == inner;
}

bool compatible(Interval a, Interval b) {
    if (a.x == b.x && a.y == b.y) {
        return true;
    }
    return !(includes(a.x, b.x) && includes(b.y, a.y))
        && !(includes(b.x, a.x) && includes(a.y, b.y));
}

bool positive_gaps(const std::array<Interval, width>& intervals, int size) {
    constexpr int gaps = 2 * (width - 1);
    constexpr int columns = gaps + width + 1;
    const int rhs = gaps + size;
    std::array<std::array<std::int64_t, columns>, width + 1> tableau{};
    std::array<int, width> basic{};
    auto& objective = tableau[size];
    for (int i = 0; i < size; ++i) {
        auto& row = tableau[i];
        for (int j = 0; j < width - 1; ++j) {
            row[j] = (intervals[i].x >> j) & 1U;
            row[width - 1 + j] = -static_cast<int>((intervals[i].y >> j) & 1U);
        }
        row[rhs] = std::popcount(intervals[i].y) - std::popcount(intervals[i].x);
        if (row[rhs] < 0) {
            for (int j = 0; j <= rhs; ++j) {
                row[j] = -row[j];
            }
        }
        row[gaps + i] = 1;
        objective[gaps + i] = 1;
        basic[i] = gaps + i;
    }
    for (int i = 0; i < size; ++i) {
        for (int j = 0; j <= rhs; ++j) {
            objective[j] -= tableau[i][j];
        }
    }

    // Exact phase I, after shifting every strictly positive gap to 1+z.
    // The tableau stores each row times the absolute basis determinant.
    // Bland's rule resolves both pivot choices.
    std::int64_t denominator = 1;
    while (objective[rhs] != 0) {
        int enter = 0;
        while (enter < rhs && objective[enter] >= 0) {
            ++enter;
        }
        if (enter == rhs) {
            return false;
        }
        int exit = -1;
        for (int i = 0; i < size; ++i) {
            if (tableau[i][enter] <= 0) {
                continue;
            }
            if (exit < 0) {
                exit = i;
                continue;
            }
            auto left = tableau[i][rhs] * tableau[exit][enter];
            auto right = tableau[exit][rhs] * tableau[i][enter];
            if (left < right || (left == right && basic[i] < basic[exit])) {
                exit = i;
            }
        }
        assert(exit >= 0);
        const auto& pivot = tableau[exit];
        std::int64_t next_denominator = pivot[enter];
        for (int i = 0; i <= size; ++i) {
            if (i == exit) {
                continue;
            }
            auto& row = tableau[i];
            std::int64_t coefficient = row[enter];
            for (int j = 0; j <= rhs; ++j) {
                std::int64_t numerator = next_denominator * row[j] - coefficient * pivot[j];
                assert(numerator % denominator == 0);
                row[j] = numerator / denominator;
            }
        }
        basic[exit] = enter;
        denominator = next_denominator;
    }
    return true;
}

struct GapExpressions {
    static constexpr int variables = 2 * (width - 1);
    static constexpr int modulus = 10007;
    using Form = std::array<int, variables>;
    std::array<Form, width> xx{};
    std::array<Form, width> yy{};
    int dimension = 0;

    static int residue(int value) {
        int result = value % modulus;
        return result < 0 ? result + modulus : result;
    }

    static void reduce(Form& row, const std::array<Form, variables>& basis) {
        for (int pivot = 0; pivot < variables; ++pivot) {
            int value = row[pivot];
            if (value == 0 || basis[pivot][pivot] == 0) {
                continue;
            }
            row[pivot] = 0;
            for (int j = pivot + 1; j < variables; ++j) {
                row[j] = residue(row[j] - value * basis[pivot][j]);
            }
        }
    }

    GapExpressions(const std::array<Interval, width>& intervals, int size) {
        static const auto inverse = [] {
            std::array<int, modulus> result{};
            result[1] = 1;
            for (int i = 2; i < modulus; ++i) {
                result[i] = residue(-(modulus / i) * result[modulus % i]);
            }
            return result;
        }();
        std::array<Form, variables> basis{};
        int determinant = 1;
        for (int k = 0; k < size; ++k) {
            Form row{};
            for (int i = 0; i < width - 1; ++i) {
                row[i] = (intervals[k].x >> i) & 1U;
                row[width - 1 + i] = ((intervals[k].y >> i) & 1U) ? modulus - 1 : 0;
            }
            reduce(row, basis);
            int p = 0;
            while (p < variables && row[p] == 0) {
                ++p;
            }
            if (p < variables) {
                int lead = row[p];
                determinant = residue(determinant * lead);
                for (int j = p; j < variables; ++j) {
                    row[j] = residue(row[j] * inverse[lead]);
                }
                basis[p] = row;
            }
        }
        std::array<int, variables> free{};
        for (int i = 0; i < variables; ++i) {
            if (basis[i][i] == 0) {
                free[dimension++] = i;
            }
        }
        int orientation = determinant > modulus / 2 ? -1 : 1;
        for (int i = 0; i < variables; ++i) {
            Form gap{};
            gap[i] = 1;
            reduce(gap, basis);
            auto& partial = i < width - 1 ? xx : yy;
            int rank = i % (width - 1);
            for (int j = 0; j < dimension; ++j) {
                int value = residue(orientation * determinant * gap[free[j]]);
                value = value > modulus / 2 ? value - modulus : value;
                partial[rank + 1][j] = partial[rank][j] + value;
            }
        }
    }

    bool possible(int ax, int ay, int bx, int by, int cx, int cy) const {
        bool positive = false;
        bool negative = false;
        for (int i = 0; i < dimension; ++i) {
            std::int64_t dx = xx[bx][i] - xx[ax][i];
            std::int64_t dy = yy[by][i] - yy[ay][i];
            std::int64_t ex = xx[cx][i] - xx[ax][i];
            std::int64_t ey = yy[cy][i] - yy[ay][i];
            std::int64_t coefficient = dx * ey - dy * ex;
            positive |= coefficient > 0;
            negative |= coefficient < 0;
            for (int j = i + 1; j < dimension; ++j) {
                coefficient = dx * (yy[cy][j] - yy[ay][j]) - dy * (xx[cx][j] - xx[ax][j])
                            + ey * (xx[bx][j] - xx[ax][j]) - ex * (yy[by][j] - yy[ay][j]);
                positive |= coefficient > 0;
                negative |= coefficient < 0;
                if (positive && negative) {
                    return true;
                }
            }
        }
        return positive == negative;
    }
};

struct RankedWires {
    Order permutation{};
    CellRanks exit_ranks{};

    RankedWires(const CellRanks& x, const CellRanks& y, int sign) {
        CellRanks entering{}, leaving{};
        std::iota(entering.begin(), entering.end(), 0);
        std::iota(leaving.begin(), leaving.end(), 0);
        std::sort(entering.begin(), entering.end(), [&](int p, int q) {
            return std::pair{x[p], sign * y[p]} < std::pair{x[q], sign * y[q]};
        });
        std::sort(leaving.begin(), leaving.end(), [&](int p, int q) {
            return std::pair{sign * y[p], x[p]} < std::pair{sign * y[q], x[q]};
        });
        for (int i = 0; i < finite; ++i) exit_ranks[leaving[i]] = i;
        for (int i = 0; i < finite; ++i) permutation[i] = exit_ranks[entering[i]];
    }
};

struct FixedDiagonalWiring {
    GridBundleSearch& checker;
    RankedWires first, second;
    InversionGraph first_graph, second_graph;

    FixedDiagonalWiring(GridBundleSearch& checker, const CellRanks& x, const CellRanks& y)
        : checker(checker), first(x, y, 1), second(x, y, -1),
          first_graph(first.permutation, finite), second_graph(second.permutation, finite) {}

    Verdict check(const std::array<int, max_variables>& mates) const {
        Order partners{};
        for (int a = 0; a < finite; ++a) {
            partners[second.exit_ranks[a]] = mates[a] < 0 ? -1 : second.exit_ranks[mates[a]];
        }
        // The x - y direction occurs inside the sector with endpoint
        // orders (x, -y) and (-y, x).
        return checker.check_matching(first.permutation, second.permutation, first_graph, second_graph, partners);
    }
};

struct RealOrders {
    const Geometry& geometry;
    const CellRanks& x;
    const CellRanks& y;
    Census& census;
    const FixedDiagonalWiring* fixed_wiring;
    Neighbors d_less{};
    std::array<Neighbors, finite> local{};
    std::array<std::array<Interval, finite>, finite> intervals{};
    std::array<Interval, width> edges{};
    std::array<int, max_variables> mates{};
    std::array<int, finite> unsupported{};
    std::array<int, finite> min_degree{};

    RealOrders(const Geometry& geometry, const CellRanks& x, const CellRanks& y, Census& census,
               const FixedDiagonalWiring* fixed_wiring = nullptr)
        : geometry(geometry), x(x), y(y), census(census), fixed_wiring(fixed_wiring) {
        for (int a = 0; a < finite; ++a) {
            local[a] = local_neighbors(geometry, a);
            unsupported[a] = std::popcount(geometry.ordinary_inc[a]) + std::popcount(geometry.ordinary_dec[a]);
            min_degree[a] = rounded(unsupported[a] - (geometry.ordinary_inc[a] != 0));
            for (int b = 0; b < finite; ++b) {
                if (a != b && x[a] <= x[b] && y[a] >= y[b]) {
                    d_less[a] |= 1U << b;
                }
                intervals[a][b] = {span(x[a], x[b]), span(y[a], y[b])};
            }
        }
    }

    static unsigned span(int a, int b) {
        return (1U << std::max(a, b)) - (1U << std::min(a, b));
    }

    static int rounded(int degree) {
        return degree + degree % 2;
    }

    struct Projected {
        std::array<Neighbors, finite> neighborhoods{};
        std::array<unsigned, finite> available{};
        std::array<int, finite> degree{};
    };

    int projected_bound(int limit, const Neighbors& difference, const GapExpressions* expressions = nullptr,
                        Projected* projected = nullptr) const {
        int sum = 0;
        for (int a = 0; a < finite && sum <= 2 * limit; ++a) {
            auto neighbors = local[a];
            unsigned vertices = geometry.off_axes[a];
            if (mates[a] >= 0) {
                vertices &= ~(1U << mates[a]);
            } else {
                sum += 2;
            }
            for (unsigned rest = vertices; rest != 0; rest &= rest - 1) {
                int b = std::countr_zero(rest);
                neighbors[b] &= vertices;
                if (mates[b] >= 0) {
                    neighbors[b] &= ~(1U << mates[b]);
                }
                for (unsigned third = neighbors[b] & rest & (rest - 1); third != 0; third &= third - 1) {
                    int c = std::countr_zero(third);
                    bool d_increasing = true;
                    bool d_decreasing = true;
                    for (auto [i, j] : {Cell{a, b}, Cell{a, c}, Cell{b, c}}) {
                        if (x[i] > x[j]) {
                            std::swap(i, j);
                        }
                        d_increasing &= !(difference[j] & (1U << i));
                        d_decreasing &= !(difference[i] & (1U << j));
                    }
                    bool positive = (x[a] < x[b]) == (y[a] < y[b]);
                    if ((!d_increasing && (!positive || !d_decreasing))
                        || (expressions && !expressions->possible(x[a], y[a], x[b], y[b], x[c], y[c]))) {
                        neighbors[b] &= ~(1U << c);
                        neighbors[c] &= ~(1U << b);
                    }
                }
            }
            int unmatched = std::popcount(vertices) - 2 * maximum_matching(vertices, neighbors);
            sum += unmatched;
            if (projected) {
                projected->neighborhoods[a] = neighbors;
                projected->available[a] = vertices;
                projected->degree[a] = unmatched + (mates[a] < 0);
            }
        }
        return sum / 2;
    }

    static bool constrained_matching(unsigned available, unsigned required, int unmatched,
                                     const Neighbors& neighbors, unsigned forbid_internal) {
        if (unmatched < 0 || std::popcount(available & ~required) < unmatched) {
            return false;
        }
        if (available == 0) {
            return unmatched == 0;
        }
        int first = std::countr_zero(available);
        unsigned partners = 0;
        int best = finite + 1;
        for (unsigned iter = available; iter != 0; iter &= iter - 1) {
            int cell = std::countr_zero(iter);
            unsigned next = available & neighbors[cell];
            if (forbid_internal & (1U << cell)) {
                next &= ~forbid_internal;
            }
            int options = std::popcount(next) + (unmatched > 0 && !(required & (1U << cell)));
            if (options == 0) {
                return false;
            }
            if (options < best) {
                best = options;
                first = cell;
                partners = next;
            }
        }
        available ^= 1U << first;
        for (; partners != 0; partners &= partners - 1) {
            unsigned pair = partners & -partners;
            if (constrained_matching(available ^ pair, required, unmatched, neighbors, forbid_internal)) {
                return true;
            }
        }
        return !(required & (1U << first))
            && constrained_matching(available, required, unmatched - 1, neighbors, forbid_internal);
    }

    static bool can_saturate(unsigned saturated, const Projected& data) {
        for (unsigned rest = saturated; rest != 0; rest &= rest - 1) {
            int a = std::countr_zero(rest);
            if (!constrained_matching(data.available[a], data.available[a], 0, data.neighborhoods[a], saturated)) {
                return false;
            }
        }
        return true;
    }

    bool feasible_saturated_set(unsigned saturated, int four_left, const Projected& data) const {
        if (!can_saturate(saturated, data)) {
            return false;
        }
        bool can_use_four = false;
        for (unsigned rest = finite_mask ^ saturated; rest != 0; rest &= rest - 1) {
            int a = std::countr_zero(rest);
            unsigned required = data.available[a] & saturated;
            auto permits = [&](int degree) {
                return data.degree[a] <= degree
                    && constrained_matching(data.available[a], required, degree - (mates[a] < 0),
                                            data.neighborhoods[a], 0);
            };
            if (!permits(2)) {
                if (four_left == 0 || !permits(4)) {
                    return false;
                }
                --four_left;
            } else if (four_left && !can_use_four) {
                can_use_four = permits(4);
            }
        }
        return four_left == 0 || can_use_four;
    }

    bool feasible_saturated_set_41(unsigned saturated, const Projected& data) const {
        if (!can_saturate(saturated, data)) {
            return false;
        }
        // The two saturated points at infinity have ordinary degree zero.
        // The third point at infinity has degree two, leaving 24 finite incidences.
        int excess = 24 - 2 * (finite - std::popcount(saturated));
        for (unsigned rest = finite_mask ^ saturated; rest != 0; rest &= rest - 1) {
            int a = std::countr_zero(rest);
            unsigned required = data.available[a] & saturated;
            int degree = std::max(2, data.degree[a]);
            const int maximum = std::min(census.ordinary_degree_cap, 2 + excess);
            for (; degree <= maximum; degree += 2) {
                if (constrained_matching(data.available[a], required, degree - (mates[a] < 0),
                                         data.neighborhoods[a], 0)) {
                    break;
                }
            }
            if (degree > maximum) {
                return false;
            }
            excess -= degree - 2;
        }
        return true;
    }

    bool choose_saturated(unsigned available, unsigned chosen, int left, int four_left,
                          const Projected& data) const {
        if (left == 0) {
            if (census.six_41) {
                return feasible_saturated_set_41(chosen, data);
            }
            return feasible_saturated_set(chosen, four_left, data);
        }
        if (std::popcount(available) < left) {
            return false;
        }
        int first = std::countr_zero(available);
        unsigned bit = 1U << first;
        available ^= bit;
        return choose_saturated(available & geometry.off_axes[first], chosen | bit, left - 1, four_left, data)
            || choose_saturated(available, chosen, left, four_left, data);
    }

    bool compatible_with_no_saturated_triple(const Projected& data) const {
        unsigned zero = 0;
        int higher = 0;
        for (int a = 0; a < finite; ++a) {
            int degree = data.degree[a];
            if (degree > (census.six_41 ? census.ordinary_degree_cap : 4)) {
                return false;
            }
            higher += degree > 2;
            if (degree == 0) {
                zero |= 1U << a;
            }
        }
        if (census.six_41) {
            for (int count = 2; count <= std::min(6, std::popcount(zero)); ++count) {
                if (choose_saturated(zero, 0, count, 0, data)) {
                    return true;
                }
            }
            return false;
        }
        return (higher == 0 && choose_saturated(zero, 0, 5, 0, data))
            || (higher <= 1 && choose_saturated(zero, 0, 6, 1, data));
    }

    void check(int single_index, int angle, int lower) {
        MateKey key = key_of(mates);
        auto& reached = census.reached[single_index];
        bool could42 = !census.six_41 && lower <= 20 && angle <= 10 && !reached[0].contains(key);
        bool could41 = (!census.no_saturated_triple || census.six_41)
                       && (census.retained_wirings || !reached[1].contains(key));
        if ((!could42 && !could41) || !census.linear[single_index].contains(key)) {
            return;
        }
        ++census.checked;
        Neighbors difference = d_less;
        for (int a = 0; a < finite; ++a) {
            for (unsigned after = difference[a]; after != 0; after &= after - 1) {
                int b = std::countr_zero(after);
                if (mates[b] >= 0) {
                    difference[a] |= 1U << mates[b];
                }
            }
        }
        for (int a = 0; a < finite; ++a) {
            if (mates[a] > a) {
                difference[a] |= difference[mates[a]];
                difference[mates[a]] = difference[a];
            }
        }
        for (int k = 0; k < finite; ++k) {
            unsigned equivalent = 1U << k;
            if (mates[k] >= 0) {
                equivalent |= 1U << mates[k];
            }
            for (int a = 0; a < finite; ++a) {
                if (difference[a] & equivalent) {
                    difference[a] |= difference[k];
                }
            }
        }
        for (int a = 0; a < finite; ++a) {
            if (difference[a] & (1U << a)) {
                return;
            }
        }
        int bound = projected_bound(could41 ? 13 : 10, difference);
        if (bound > 13 || (bound > 10 && !could41) || !positive_gaps(edges, width - single_index)) {
            return;
        }
        if (census.quadratic) {
            GapExpressions expressions(edges, width - single_index);
            Projected data;
            bound = projected_bound(could41 ? 13 : 10, difference, &expressions,
                                    census.no_saturated_triple ? &data : nullptr);
            if (census.no_saturated_triple && bound <= (census.six_41 ? 13 : 10)
                && !compatible_with_no_saturated_triple(data)) {
                return;
            }
        }
        if (could42 && bound <= 10) {
            census.mark(mates, single_index, 0);
        }
        if (could41 && bound <= 13) {
            if (fixed_wiring) {
                ++census.checked_wiring;
                const Verdict result = fixed_wiring->check(mates);
                if (result == Verdict::impossible) return;
                census.undecided_wiring += result == Verdict::budget;
                census.record_wiring(mates, result);
            }
            census.mark(mates, single_index, 1);
        }
    }

    void visit(unsigned available, int singles, int pair_count, int lower, int angle) {
        if (lower > (census.no_saturated_triple && !census.six_41 ? 20 : 26)
            || std::popcount(available) < singles) {
            return;
        }
        if (available == 0) {
            check(width - pair_count, angle, lower);
            return;
        }
        int first = std::countr_zero(available);
        unsigned partners = available & (geometry.inc_before[first] | geometry.inc_after[first]);
        for (unsigned rest = available & (available - 1); rest != 0; rest &= rest - 1) {
            int a = std::countr_zero(rest);
            unsigned next = available & (geometry.inc_before[a] | geometry.inc_after[a]);
            if (std::popcount(next) < std::popcount(partners)) {
                first = a;
                partners = next;
            }
        }
        available ^= 1U << first;
        if (singles > 0) {
            mates[first] = -1;
            visit(available, singles - 1, pair_count,
                  lower - min_degree[first] + rounded(unsupported[first] + 1) + 1, angle);
        }
        if (std::popcount(available) <= singles) {
            return;
        }
        for (; partners != 0; partners &= partners - 1) {
            int second = std::countr_zero(partners);
            Interval interval = intervals[first][second];
            bool allowed = std::all_of(edges.begin(), edges.begin() + pair_count,
                                       [&](Interval old) { return compatible(interval, old); });
            if (!allowed) {
                continue;
            }
            edges[pair_count] = interval;
            mates[first] = second;
            mates[second] = first;
            bool unsupported_edge = geometry.ordinary_inc[first] & (1U << second);
            int refined = lower - min_degree[first] - min_degree[second]
                        + rounded(unsupported[first] - unsupported_edge)
                        + rounded(unsupported[second] - unsupported_edge);
            visit(available ^ (1U << second), singles, pair_count + 1, refined, angle);
        }
    }
};

bool read_axis_ranks(const std::string& field, Permutation& ranks) {
    std::istringstream input(field);
    unsigned used = 0;
    for (int rank = 0; rank < width; ++rank) {
        int label;
        if (!(input >> label) || label < 0 || label >= width || (used & (1U << label))) {
            return false;
        }
        ranks[label] = rank;
        used |= 1U << label;
    }
    input >> std::ws;
    return input.eof();
}

int retained_order_census(const std::vector<int>& cycles, const std::string& name, const char* path, int nodes,
                          const char* retained_path) {
    std::ifstream input(path);
    std::string row;
    if (!std::getline(input, row) || row != "order,status,rows,columns,first_sector,second_sector") {
        std::cerr << "Expected a direct order candidate table\n";
        return 2;
    }
    const auto cells = grid_cells(cycles);
    auto census = std::make_unique<Census>(cells, true, true, true, 4);
    std::ofstream retained;
    if (retained_path) {
        retained.open(retained_path);
        if (!retained) return 2;
        retained << "order,reflected,status";
        for (int i = 0; i < finite; ++i) retained << ",mate_" << i;
        retained << '\n';
        census->retained_wirings = &retained;
    }
    std::optional<GridBundleSearch> checker;
    if (nodes) checker.emplace(finite, nodes, 11, 2, 4, false, 0, true);
    std::size_t checked = 0;
    while (std::getline(input, row)) {
        std::istringstream fields(row);
        std::string order, status, x_field, y_field;
        Permutation x{}, y{};
        if (!std::getline(fields, order, ',') || !std::getline(fields, status, ',') ||
            !std::getline(fields, x_field, ',') || !std::getline(fields, y_field, ',') ||
            (status != "possible" && status != "budget") ||
            !read_axis_ranks(x_field, x) || !read_axis_ranks(y_field, y)) {
            std::cerr << "Invalid direct order candidate at row " << checked + 2 << '\n';
            return 2;
        }
        ++checked;
        if (retained_path) census->order_index = order;
        // Normalize the third direction to positive slope. The direct order
        // search allows it in either sector, so reflect y in the second case.
        for (bool reflected : {false, true}) {
            census->reflected = reflected;
            CellRanks xx{}, yy{};
            for (int i = 0; i < finite; ++i) {
                const auto [a, b] = cells[i];
                xx[i] = x[a];
                yy[i] = reflected ? width - 1 - y[b] : y[b];
            }
            Geometry geometry(xx, yy);
            if (geometry.degree_bound() > 13) continue;
            const int angle = angle_bound(geometry, 13);
            if (angle > 13) continue;
            std::optional<FixedDiagonalWiring> fixed_wiring;
            if (checker) fixed_wiring.emplace(*checker, xx, yy);
            RealOrders orders(geometry, xx, yy, *census, fixed_wiring ? &*fixed_wiring : nullptr);
            const int initial = std::accumulate(orders.min_degree.begin(), orders.min_degree.end(), 0);
            orders.visit(finite_mask, 2, 0, initial, angle);
        }
    }
    std::cout << "cycles,singles,eligible_41";
    for (int i = 0; i < finite; ++i) std::cout << ",mate_" << i;
    std::cout << '\n';
    census->export_exclusions(std::cout, name);
    std::cerr << name << ": checked " << checked << " order pairs and retained "
              << census->reached[1][1].size() << " of " << census->linear[1].size()
              << " labelled diagonal matchings\n";
    if (checker) {
        std::cerr << name << ": checked " << census->checked_wiring << " fixed wirings, "
                  << census->undecided_wiring << " reached the state limit\n";
    }
    if (retained_path) {
        retained.close();
        if (!retained) return 1;
    }
    return 0;
}

int main(int argc, char** argv) {
    const std::vector<std::vector<int>> types{{7}, {2, 5}, {3, 4}, {2, 2, 3}};
    const std::string_view mode = argc > 1 ? argv[1] : "";
    if (mode == "--six-order-candidates") {
        if (argc < 4 || argc > 6) return 2;
        const int nodes = argc >= 5 ? std::stoi(argv[4]) : 0;
        if (argc >= 5 && nodes < 1) return 2;
        for (const auto& cycles : types) {
            std::string name;
            for (int length : cycles) {
                name += (name.empty() ? "" : "+") + std::to_string(length);
            }
            if (name == argv[2]) {
                return retained_order_census(cycles, name, argv[3], nodes, argc == 6 ? argv[5] : nullptr);
            }
        }
        return 2;
    }
    if (mode == "--seven-universe" || mode == "--six-universe") {
        const int singles = mode == "--six-universe" ? 2 : 0;
        std::cout << "cycles";
        for (int i = 0; i < finite; ++i) {
            std::cout << ",mate_" << i;
        }
        std::cout << '\n';
        for (const auto& cycles : types) {
            std::string name;
            for (int length : cycles) {
                name += (name.empty() ? "" : "+") + std::to_string(length);
            }
            if (argc > 2 && name != argv[2]) {
                continue;
            }
            DiagonalMatchings search{width, grid_cells(cycles)};
            auto accept = [&](const auto&, const auto&, const auto&) {
                std::cout << name;
                for (int i = 0; i < finite; ++i) {
                    std::cout << ',' << search.mates[i];
                }
                std::cout << '\n';
            };
            search.visit(finite_mask, singles, Equations{{}, finite}, accept);
        }
        return 0;
    }
    bool six_41 = argc > 1 && std::string_view(argv[1]) == "--six-no-saturated-41";
    bool no_saturated_triple = six_41 || (argc > 1 && std::string_view(argv[1]) == "--six-no-saturated");
    bool quadratic = no_saturated_triple || (argc > 1 && std::string_view(argv[1]) == "--diagonals");
    bool diagonal = quadratic || (argc > 1 && std::string_view(argv[1]) == "--linear-diagonals");
    int option = diagonal ? 2 : 1;
    std::ofstream exclusions;
    if (diagonal && argc > option + 1) {
        exclusions.open(argv[option + 1]);
        if (!exclusions) {
            std::cerr << "Cannot open exclusions file\n";
            return 2;
        }
        exclusions << "cycles,singles,eligible_41";
        for (int i = 0; i < finite; ++i) {
            exclusions << ",mate_" << i;
        }
        exclusions << '\n';
    }
    std::cout << "cycles,x_orders,total,degree_42,degree_41,matching_42,matching_41";
    if (diagonal) {
        std::cout << ",linear_7,eligible_42_7,eligible_41_7,linear_6,eligible_42_6,eligible_41_6,checked";
    }
    std::cout << '\n';
    for (const auto& cycles : types) {
        std::string name;
        for (int cycle : cycles) {
            name += (name.empty() ? "" : "+") + std::to_string(cycle);
        }
        if (argc > option && name != argv[option]) {
            continue;
        }
        const auto cells = grid_cells(cycles);
        const auto automorphisms = x_automorphisms(cells);
        auto census = diagonal ? std::make_unique<Census>(cells, quadratic, no_saturated_triple, six_41) : nullptr;
        std::uint64_t total = 0;
        std::uint64_t x_orders = 0;
        std::array<std::uint64_t, 2> degree{};
        std::array<std::uint64_t, 2> matching{};
        auto x = identity();
        do {
            if (!representative(x, automorphisms)) {
                continue;
            }
            ++x_orders;
            CellRanks xx{};
            for (int i = 0; i < finite; ++i) {
                // x is rank by label; using the inverse convention for both
                // permutations yields the same exhaustive order family.
                int label = cells[i].first;
                xx[i] = static_cast<int>(std::find(x.begin(), x.end(), label) - x.begin());
            }
            auto y = identity();
            do {
                ++total;
                CellRanks yy{};
                for (int i = 0; i < finite; ++i) {
                    yy[i] = y[cells[i].second];
                }
                Geometry geometry(xx, yy);
                int bound = geometry.degree_bound();
                degree[0] += bound <= 10;
                degree[1] += bound <= 13;
                if (bound <= 13) {
                    int matching_bound = angle_bound(geometry, 13);
                    matching[0] += matching_bound <= 10;
                    matching[1] += matching_bound <= 13;
                    if (census && matching_bound <= (no_saturated_triple && !six_41 ? 10 : 13)) {
                        RealOrders orders(geometry, xx, yy, *census);
                        int initial = std::accumulate(orders.min_degree.begin(), orders.min_degree.end(), 0);
                        if (!no_saturated_triple) {
                            orders.visit(finite_mask, 0, 0, initial, matching_bound);
                        }
                        orders.visit(finite_mask, 2, 0, initial, matching_bound);
                    }
                }
            } while (std::next_permutation(y.begin(), y.end()));
        } while (std::next_permutation(x.begin(), x.end()));
        std::cout << name << ',' << x_orders << ',' << total << ',' << degree[0] << ',' << degree[1]
                  << ',' << matching[0] << ',' << matching[1];
        if (census) {
            for (int i = 0; i < 2; ++i) {
                std::cout << ',' << census->linear[i].size() << ',' << census->reached[i][0].size()
                          << ',' << census->reached[i][1].size();
            }
            std::cout << ',' << census->checked;
            if (exclusions.is_open()) {
                census->export_exclusions(exclusions, name);
            }
        }
        std::cout << std::endl;
    }
}
