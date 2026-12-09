#include "grid_bundle_wiring.hpp"
#include "grid_four_hub_wiring.hpp"
#include "grid_singleton_wiring.hpp"
#include "grid_unbundled_wiring.hpp"

#include <iostream>
#include <optional>
#include <string>

bool read_order(Order& order, int size) {
    Mask seen = 0;
    for (int i = 0; i < size; ++i) {
        int rank;
        if (!(std::cin >> rank) || rank < 0 || rank >= size || (seen & (1U << rank))) return false;
        seen |= 1U << rank;
        order[i] = rank;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc < 4 || argc > 6) return 2;
    const int size = std::stoi(argv[1]), budget = std::stoi(argv[2]), states = std::stoi(argv[3]);
    const std::string mode = argc >= 5 ? argv[4] : "";
    const bool bundled = mode == "--bundle-65" || mode == "--bundle-66";
    const bool singleton_20 = mode == "--singleton-bundle";
    const bool singleton_72 = mode == "--singleton-72";
    const bool singleton_22 = mode == "--singleton-22";
    const bool singleton = singleton_20 || singleton_72 || singleton_22;
    const bool four_hub = mode == "--four-hub-72";
    const int max_size = four_hub ? 20 : (singleton_22 || singleton_72) ? 19 : 18;
    if (size < 2 || size > max_size || budget < 0 || states < 1 ||
        (!mode.empty() && mode != "--factor" && mode != "--forbid-contractible" && !bundled && !singleton && !four_hub) ||
        ((singleton_20 || singleton_72) != (argc == 6)) ||
        ((singleton_20 || singleton_72) && (size != (singleton_20 ? 17 : 19) || (budget != 1 && budget != 3))) ||
        (singleton_22 && (size != 19 || budget != 1)) ||
        (four_hub && (size != 20 || budget != 4)) ||
        (mode == "--forbid-contractible" && (size != 18 || budget != 6)) ||
        (bundled && (size != 18 || (budget != 2 && budget != 4)))) return 2;
    UnbundledWiring checker(size, states, mode == "--factor", mode == "--forbid-contractible");
    std::optional<GridBundleSearch> bundle;
    std::optional<SingletonBundleSearch> singleton_search;
    std::optional<FourHubWiring> four_hub_search;
    if (four_hub) four_hub_search.emplace(states);
    if (bundled) {
        const int total_ordinary = mode == "--bundle-65" ? 15 : 12;
        const int maximum_degree = mode == "--bundle-65" ? 4 : budget;
        bundle.emplace(size, states, total_ordinary - budget, budget, maximum_degree);
    }
    if (singleton) {
        auto signatures = singleton_22 ? singleton_22_signatures() : singleton_signatures(argv[5], budget);
        if (signatures.empty()) return 2;
        const int ordinary = singleton_22 ? 9 : (singleton_72 ? 13 : 14) - budget;
        singleton_search.emplace(size, states, budget, ordinary, std::move(signatures));
    }
    std::cout << "order,status\n";
    std::uint64_t index;
    while (std::cin >> index) {
        Order first{}, second{};
        int hub = -1;
        if (singleton && (!(std::cin >> hub) || hub < 0 || hub >= size || hub % 2)) return 2;
        if (!read_order(first, size) || !read_order(second, size)) return 2;
        bool graph_passed = false;
        Verdict verdict;
        if (bundle) verdict = bundle->check(first, second, graph_passed);
        else if (singleton_search) verdict = singleton_search->check(first, second, hub, graph_passed);
        else if (four_hub_search) verdict = four_hub_search->check(first, second, graph_passed);
        else verdict = checker.check_pair(first, second, budget, graph_passed);
        const char* status = verdict == Verdict::possible ? "possible" :
                             verdict == Verdict::budget ? "budget" : "excluded";
        std::cout << index << ',' << status << '\n';
    }
    return std::cin.eof() ? 0 : 2;
}
