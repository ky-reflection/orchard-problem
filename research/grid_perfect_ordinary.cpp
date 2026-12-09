// Check two dual wiring sectors with few ordinary crossings beyond the parity minimum.
#include "grid_bundle_wiring.hpp"
#include "grid_four_line.hpp"
#include "grid_four_hub_wiring.hpp"
#include "grid_singleton_wiring.hpp"
#include "grid_unbundled_wiring.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <optional>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Ranks = std::vector<int>;
using Column = std::pair<int, int>;

std::vector<Ranks> row_symmetries(const std::vector<Column>& columns) {
    auto fixed = columns;
    std::sort(fixed.begin(), fixed.end());
    Ranks mapping(columns.size());
    std::iota(mapping.begin(), mapping.end(), 0);
    // In a singleton chart the last row label is fixed by every symmetry.
    const auto permutable_end = mapping.end() - (columns.back().first == columns.back().second);
    std::vector<Ranks> result;
    do {
        std::vector<Column> image;
        for (auto [a, b] : columns) {
            image.emplace_back(std::min(mapping[a], mapping[b]), std::max(mapping[a], mapping[b]));
        }
        std::sort(image.begin(), image.end());
        if (image == fixed) result.push_back(mapping);
    } while (std::next_permutation(mapping.begin(), permutable_end));
    return result;
}

bool representative(const Ranks& rows, const std::vector<Ranks>& maps) {
    for (const auto& mapping : maps) {
        for (bool reverse : {false, true}) {
            for (int i = 0; i < static_cast<int>(rows.size()); ++i) {
                const int image = mapping[reverse ? rows[rows.size() - 1 - i] : rows[i]];
                if (image < rows[i]) return false;
                if (image > rows[i]) break;
            }
        }
    }
    return true;
}

std::uint64_t rank_code(const Ranks& ranks) {
    std::uint64_t code = 0;
    for (int rank : ranks) code = (code << 4) | static_cast<unsigned>(rank);
    return code;
}

std::vector<int> axis_classes(int width, const std::vector<Ranks>& maps) {
    std::unordered_map<std::uint64_t, int> classes;
    Ranks ranks(width), image(width);
    std::iota(ranks.begin(), ranks.end(), 0);
    int index = 0;
    do {
        if (!representative(ranks, maps)) continue;
        for (const auto& map : maps) {
            for (int i = 0; i < width; ++i) image[i] = map[ranks[i]];
            if (image.front() > image.back()) std::reverse(image.begin(), image.end());
            classes.try_emplace(rank_code(image), index);
        }
        ++index;
    } while (std::next_permutation(ranks.begin(), ranks.end()));
    std::vector<int> column_classes;
    do {
        if (ranks.front() < ranks.back()) column_classes.push_back(classes.at(rank_code(ranks)));
    } while (std::next_permutation(ranks.begin(), ranks.end()));
    return column_classes;
}

std::vector<bool> twin_representatives(const std::vector<Column>& columns) {
    const int width = static_cast<int>(columns.size());
    std::vector<Column> twins;
    for (int a = 0; a < width; ++a) {
        for (int b = a + 1; b < width; ++b) {
            if (columns[a] == columns[b]) twins.emplace_back(a, b);
        }
    }
    if (twins.empty()) return {};
    auto key = [&](Ranks order) {
        Order position{};
        for (int i = 0; i < width; ++i) position[order[i]] = i;
        for (auto [a, b] : twins) {
            if (position[a] > position[b]) std::swap(order[position[a]], order[position[b]]);
        }
        return rank_code(order);
    };
    Ranks columns_order(width);
    std::iota(columns_order.begin(), columns_order.end(), 0);
    std::vector<bool> kept;
    do {
        if (columns_order.front() > columns_order.back()) continue;
        const Ranks reversed(columns_order.rbegin(), columns_order.rend());
        kept.push_back(rank_code(columns_order) == std::min(key(columns_order), key(reversed)));
    } while (std::next_permutation(columns_order.begin(), columns_order.end()));
    return kept;
}

int main(int argc, char** argv) {
    std::optional<std::pair<int, int>> row_range;
    if (argc >= 5 && std::string(argv[argc - 3]) == "--row-range") {
        const int begin = std::stoi(argv[argc - 2]), end = std::stoi(argv[argc - 1]);
        if (begin < 0 || end <= begin) return 2;
        row_range = {begin, end};
        argc -= 3;
    }
    bool exchange_axes = false, reduce_twins = false, factor_wiring = false, forbid_contractible = false;
    while (argc >= 3) {
        const std::string option = argv[argc - 1];
        if (option == "--axis-exchange") exchange_axes = true;
        else if (option == "--column-twins") reduce_twins = true;
        else if (option == "--factor-wiring") factor_wiring = true;
        else if (option == "--forbid-contractible") forbid_contractible = true;
        else break;
        --argc;
    }
    const char* candidate_path = nullptr;
    if (argc >= 4 && std::string(argv[argc - 2]) == "--candidates") {
        candidate_path = argv[argc - 1];
        argc -= 2;
    }
    if (argc < 2 || argc > 9) return 2;
    const int limit = argc >= 3 ? std::stoi(argv[2]) : 300000;
    const std::string mode = argc >= 4 ? argv[3] : "";
    const bool singleton_20 = mode == "singleton-bundle";
    const bool singleton_72 = mode == "singleton-72";
    const bool singleton_22 = mode == "singleton-22";
    const bool singleton = singleton_20 || singleton_72 || singleton_22;
    const bool four_hub = mode == "four-hub-72";
    const bool exceptional = mode == "bundle-exception";
    const bool separate_saturated = mode == "bundle-saturation";
    const bool bundled = mode == "bundle" || exceptional || separate_saturated;
    const bool four_line = mode == "four-line-d0" || mode == "four-line-d2" || mode == "four-line-d4";
    const int four_line_degree = four_line ? mode.back() - '0' : 0;
    if (((singleton_20 || singleton_72) && argc != 6) || ((singleton_22 || four_hub) && argc != 4) ||
        (!singleton && argc >= 5 && !bundled)) return 2;
    const int excess = argc == 4 && !bundled && !four_line && !singleton && !four_hub ? std::stoi(argv[3]) : 0;
    const int skipped = singleton_22 ? 1 : singleton ? std::stoi(argv[4]) : argc >= 6 ? std::stoi(argv[5]) : 0;
    const int ordinary = singleton_72 ? 13 - skipped : singleton_20 ? 14 - skipped
                                                                  : argc >= 5 ? std::stoi(argv[4]) : 9;
    const int degree = argc >= 7 ? std::stoi(argv[6]) : 2;
    const int minimum_degree_four = argc >= 8 ? std::stoi(argv[7]) : 0;
    if (limit < 1 || excess < 0 || excess > 6) return 2;
    std::istringstream input(argv[1]);
    std::vector<Column> rows, columns;
    std::string part;
    while (std::getline(input, part, '+')) {
        const int length = std::stoi(part);
        const int start = static_cast<int>(rows.size());
        if (length < 2 || start + length > (four_hub ? 10 : 9)) return 2;
        for (int i = 0; i < length; ++i) {
            rows.emplace_back(start + i, start + (i + 1) % length);
            const int a = start + i;
            const int b = start + (i + length - 1) % length;
            columns.emplace_back(std::min(a, b), std::max(a, b));
        }
    }
    if (singleton) {
        const std::size_t regular = singleton_20 ? 8 : 9;
        if (rows.size() != regular || (skipped != 1 && skipped != 3)) return 2;
        rows.emplace_back(regular, regular);
        columns.emplace_back(regular, regular);
    }
    const int width = static_cast<int>(rows.size());
    const int size = 2 * width - singleton;
    if (width < 2 || (forbid_contractible && (size != 18 || excess != 6 || bundled || four_line)) ||
        (factor_wiring && (bundled || four_line || singleton || four_hub)) ||
        (four_hub && width != 10) ||
        (four_line && width != 8) || (bundled && (ordinary < 0 || ordinary > size ||
                                skipped < 0 || skipped > size || skipped % 2 || (degree != 2 && degree != 4))) ||
        (exceptional && (!skipped || degree != 2)) ||
        minimum_degree_four < 0 || minimum_degree_four > size ||
        (minimum_degree_four && degree != 4)) {
        return 2;
    }
    const auto maps = row_symmetries(columns);
    const auto column_classes = exchange_axes ? axis_classes(width, maps) : std::vector<int>{};
    const auto twin_columns = reduce_twins ? twin_representatives(columns) : std::vector<bool>{};
    UnbundledWiring sorter(size, limit, factor_wiring, forbid_contractible);
    FourLineSearch four_line_search(size, limit, four_line_degree);
    std::optional<GridBundleSearch> bundle_search;
    std::optional<SingletonBundleSearch> singleton_search;
    std::optional<FourHubWiring> four_hub_search;
    if (four_hub) four_hub_search.emplace(limit);
    if (bundled) {
        bundle_search.emplace(size, limit, ordinary, skipped, degree, exceptional,
                              minimum_degree_four, separate_saturated);
    }
    if (singleton) {
        auto signatures = singleton_22 ? singleton_22_signatures() : singleton_signatures(argv[5], skipped);
        if (signatures.empty()) return 2;
        singleton_search.emplace(size, limit, skipped, ordinary, std::move(signatures));
    }
    std::ofstream candidates;
    if (argc == 9) {
        if (candidate_path) return 2;
        candidate_path = argv[8];
    }
    if (candidate_path) {
        candidates.open(candidate_path);
        if (!candidates) return 2;
        candidates << "order,status,rows,columns,first_sector,second_sector\n";
    }
    std::uint64_t checked = 0, graph_failed = 0, wiring_failed = 0, budget = 0, possible = 0, row_orders = 0;
    std::uint64_t exchanged = 0, twins = 0;
    std::uint64_t columns_per_row = 1;
    for (int i = 3; i <= width; ++i) columns_per_row *= i;
    int all_row_orders = 0;
    Ranks x(width);
    std::iota(x.begin(), x.end(), 0);
    do {
        if (!representative(x, maps)) continue;
        const int row_index = all_row_orders++;
        if (row_range && (row_index < row_range->first || row_index >= row_range->second)) continue;
        ++row_orders;
        Order x_rank{};
        for (int i = 0; i < width; ++i) x_rank[x[i]] = i;
        Ranks y(width);
        std::iota(y.begin(), y.end(), 0);
        std::uint64_t column_index = 0;
        do {
            if (y.front() > y.back()) continue;
            ++checked;
            if (!twin_columns.empty() && !twin_columns[column_index]) {
                ++column_index;
                ++twins;
                continue;
            }
            // Transposition makes this column order a row order. Its
            // canonical row class may already be covered by an earlier row.
            if (exchange_axes && column_classes[column_index] < row_index) {
                ++column_index;
                ++exchanged;
                continue;
            }
            const auto order_index = row_index * columns_per_row + column_index++;
            Order y_rank{};
            for (int i = 0; i < width; ++i) y_rank[y[i]] = i;

            auto exit_rank = [&](int row, int column) {
                auto [a, b] = columns[column];
                int other = row == a ? b : a;
                return 2 * y_rank[column] + (x_rank[row] > x_rank[other]);
            };
            Order first{}, second{};
            const int hub = singleton ? 2 * y_rank[width - 1] : -1;
            if (singleton) {
                int entering = 0;
                for (int row : x) {
                    auto [a, b] = rows[row];
                    if (y_rank[a] > y_rank[b]) std::swap(a, b);
                    const int ra = exit_rank(row, a) - (2 * y_rank[a] > hub);
                    const int rb = exit_rank(row, b) - (2 * y_rank[b] > hub);
                    first[entering] = ra;
                    second[entering] = reverse_singleton_groups(rb, hub, size);
                    ++entering;
                    if (a != b) {
                        first[entering] = rb;
                        second[entering] = reverse_singleton_groups(ra, hub, size);
                        ++entering;
                    }
                }
            } else {
                for (int i = 0; i < width; ++i) {
                    const int row = x[i];
                    auto [a, b] = rows[row];
                    if (y_rank[a] > y_rank[b]) std::swap(a, b);
                    first[2 * i] = exit_rank(row, a);
                    first[2 * i + 1] = exit_rank(row, b);
                }
                for (int i = 0; i < size; ++i) {
                    const int rank = first[i ^ 1];
                    second[i] = reverse_paired_groups(rank, size);
                }
            }
            bool graph_passed = false;
            Verdict outcome;
            if (bundled) {
                outcome = bundle_search->check(first, second, graph_passed);
            } else if (singleton) {
                outcome = singleton_search->check(first, second, hub, graph_passed);
            } else if (four_line) {
                outcome = four_line_search.check(first, second, graph_passed);
            } else if (four_hub_search) {
                outcome = four_hub_search->check(first, second, graph_passed);
            } else {
                outcome = sorter.check_pair(first, second, excess, graph_passed);
            }
            if (!graph_passed) {
                ++graph_failed;
            } else if (outcome == Verdict::impossible) {
                ++wiring_failed;
            } else if (outcome == Verdict::budget) {
                ++budget;
            } else {
                ++possible;
                if (possible <= 8) {
                    std::cerr << "row";
                    for (int v : x) std::cerr << ' ' << v;
                    std::cerr << " column";
                    for (int v : y) std::cerr << ' ' << v;
                    std::cerr << '\n';
                }
            }
            if (candidates.is_open() && outcome != Verdict::impossible) {
                auto emit = [&](const auto& sequence, int length) {
                    for (int i = 0; i < length; ++i) {
                        if (i) candidates << ' ';
                        candidates << sequence[i];
                    }
                };
                candidates << order_index << ',' << (outcome == Verdict::possible ? "possible" : "budget") << ',';
                emit(x, width);
                candidates << ',';
                emit(y, width);
                candidates << ',';
                emit(first, size);
                candidates << ',';
                emit(second, size);
                candidates << '\n';
            }
        } while (std::next_permutation(y.begin(), y.end()));
    } while (std::next_permutation(x.begin(), x.end()));
    if (row_range && row_range->second > all_row_orders) return 2;
    std::cout << "support,symmetries,row_orders,checked,matching_excluded,wiring_excluded,unknown,possible";
    if (exchange_axes) std::cout << ",axis_exchange_excluded";
    if (reduce_twins) std::cout << ",column_twin_excluded";
    std::cout << '\n'
              << argv[1] << ',' << maps.size() << ',' << row_orders << ',' << checked << ',' << graph_failed
              << ',' << wiring_failed << ',' << budget << ',' << possible;
    if (exchange_axes) std::cout << ',' << exchanged;
    if (reduce_twins) std::cout << ',' << twins;
    std::cout << '\n';
    if (candidates.is_open()) {
        candidates.close();
        if (!candidates) return 1;
    }
    return 0;
}
