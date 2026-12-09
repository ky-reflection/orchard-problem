// Exhaustive integer grids for the 17-point orchard normal form.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

constexpr int width = 7;
using Mask = std::uint64_t;
using Axis = std::array<int, width>;

struct Pair {
    unsigned columns;
    unsigned diagonals;
    Mask cells;
};

struct Search {
    std::array<std::vector<Pair>, width> rows;
    std::array<unsigned, width + 1> future_diagonals{};
    std::vector<Mask> lines;
    std::array<std::uint64_t, 46> histogram{};
    std::uint64_t suitable_diagonals = 0;
    int best = 0;
    Mask witness = 0;

    Search(const Axis& x, const Axis& y) {
        std::array<unsigned, width * width> diagonals{};
        for (int iy = 0; iy < width; ++iy) {
            for (int ix = 0; ix < width; ++ix) {
                auto diagonal = 1U << (x[ix] - y[iy] + y.back());
                diagonals[iy * width + ix] = diagonal;
                future_diagonals[iy] |= diagonal;
            }
            for (int a = 0; a < width; ++a) {
                for (int b = a + 1; b < width; ++b) {
                    auto column_pair = (1U << a) | (1U << b);
                    rows[iy].push_back({
                        column_pair,
                        diagonals[iy * width + a] | diagonals[iy * width + b],
                        static_cast<Mask>(column_pair) << (iy * width),
                    });
                }
            }
        }
        for (int iy = width - 1; iy >= 0; --iy) {
            future_diagonals[iy] |= future_diagonals[iy + 1];
        }

        // An integer line is identified by a primitive direction and the
        // constant dx*y - dy*x. Axis lines and slope one are counted separately.
        std::map<std::array<int, 3>, Mask> determined;
        for (int a = 0; a < width * width; ++a) {
            for (int b = a + 1; b < width * width; ++b) {
                int dx = x[b % width] - x[a % width];
                int dy = y[b / width] - y[a / width];
                if (dx == 0 || dy == 0 || dx == dy) {
                    continue;
                }
                int divisor = std::gcd(dx, dy);
                dx /= divisor;
                dy /= divisor;
                std::array<int, 3> key{dx, dy, dx * y[a / width] - dy * x[a % width]};
                determined[key] |= (Mask{1} << a) | (Mask{1} << b);
            }
        }
        for (auto [key, cells] : determined) {
            if (std::popcount(cells) >= 3) {
                lines.push_back(cells);
            }
        }
    }

    void visit(int row, unsigned one_column, unsigned full_column,
               unsigned one_diagonal, unsigned full_diagonal, Mask points) {
        if (std::popcount(one_diagonal & ~future_diagonals[row]) > 2) {
            return;
        }
        if (row == width - 1 && (one_column | full_column) != (1U << width) - 1) {
            return;
        }
        if (row == width) {
            int pairs = std::popcount(full_diagonal);
            if (pairs < width - 1) {
                return;
            }
            ++suitable_diagonals;
            int total = 2 * width + 1 + pairs;
            for (Mask line : lines) {
                int on_line = std::popcount(points & line);
                if (on_line > 3) {
                    return;
                }
                total += on_line == 3;
            }
            if (total >= static_cast<int>(histogram.size())) {
                std::cerr << "Unexpected improvement: " << total << "  support: " << points << '\n';
                std::exit(3);
            }
            ++histogram[total];
            if (total > best) {
                best = total;
                witness = points;
            }
            return;
        }

        for (Pair choice : rows[row]) {
            if ((choice.columns & full_column) || (choice.diagonals & full_diagonal)) {
                continue;
            }
            visit(row + 1, one_column ^ choice.columns, full_column | (one_column & choice.columns),
                  one_diagonal ^ choice.diagonals, full_diagonal | (one_diagonal & choice.diagonals),
                  points | choice.cells);
        }
    }
};

void generate_axes(int span, std::vector<Axis>& output, Axis& axis, int position) {
    if (position == width) {
        output.push_back(axis);
        return;
    }
    for (int value = axis[position - 1] + 1; value <= span - (width - 1 - position); ++value) {
        axis[position] = value;
        generate_axes(span, output, axis, position + 1);
    }
}

void print_axis(const Axis& axis) {
    for (int coordinate : axis) {
        std::cout << coordinate;
    }
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: lattice_grids span\n";
        return 2;
    }
    int span = std::stoi(argv[1]);
    if (span < 6 || span > 9) {
        return 2;
    }

    Axis axis{};
    std::vector<Axis> axes;
    generate_axes(span, axes, axis, 1);
    std::cout << "x,y,diagonal_supports,no_four,best,witness\n";
    for (std::size_t i = 0; i < axes.size(); ++i) {
        for (std::size_t j = i; j < axes.size(); ++j) {
            Search search(axes[i], axes[j]);
            search.visit(0, 0, 0, 0, 0, 0);
            print_axis(axes[i]);
            std::cout << ',';
            print_axis(axes[j]);
            std::cout << ',' << search.suitable_diagonals << ','
                      << std::accumulate(search.histogram.begin(), search.histogram.end(), std::uint64_t{0})
                      << ',' << search.best << ',' << search.witness << std::endl;
        }
    }
}
