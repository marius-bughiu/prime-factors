// Exhaustive fixed-denominator parity census. Uses ordinary residue pairs only.
// Build with c++ -std=c++20 -O2 discoveries/support/eighth_endpoint_census.cpp -o build/eighth-endpoints
#include <algorithm>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Word = std::uint64_t;
using Index = std::uint32_t;
constexpr Index min_width = 8;
constexpr Index max_width = 1u << 17;
constexpr Word odd_positions = 0xaaaaaaaaaaaaaaaaULL; // Numerator one occupies bit 63.

struct State {
    Index p;
    Index q;
    bool product_carry;
};

Index parse_width(std::string_view input) {
    Index width{};
    const auto [end, error] = std::from_chars(input.data(), input.data() + input.size(), width);
    if (error != std::errc{} || end != input.data() + input.size() ||
        !std::has_single_bit(width) || width < min_width || width > max_width) {
        throw std::invalid_argument("each width must be a power of two from 8 through 131072");
    }
    return width;
}

// Newton's update doubles the number of correct low bits. Every product below
// multiplies residues smaller than 2^17 in a 64-bit word. Verify the inverse once
// before using it in any public panel.
Index inverse_mod_width(Index p, Index width) {
    const Word mask = width - 1;
    Word inverse = 1;
    const auto required_bits = static_cast<Index>(std::bit_width(mask));
    for (Index correct_bits = 1; correct_bits < required_bits; correct_bits *= 2) {
        const Word product = (p * inverse) & mask;
        inverse = (inverse * ((width + 2 - product) & mask)) & mask;
    }
    if (((p * inverse) & mask) != 1) {
        throw std::logic_error("invalid odd modular inverse");
    }
    return static_cast<Index>(inverse);
}

bool census(Index width) {
    const Index d = width / 8;
    const Index cutoff = d + 1;
    const Index blocks = (cutoff + 63) / 64;
    const Index shift = static_cast<Index>(std::countr_zero(width));
    const Index classes = width / 4;
    std::vector<Word> columns(static_cast<std::size_t>(classes) * blocks);
    std::vector<Word> odd_mask(blocks, odd_positions);
    std::vector<Index> inverses(classes);
    if (const Index last_bits = cutoff % 64; last_bits != 0) {
        odd_mask.back() &= (~Word{0}) << (64 - last_bits);
    }

    // Only p = 1 modulo 4 is needed after choosing the common sign. The
    // largest possible j*p is below 2^32; widening also covers products p*q.
    for (Index p = 1; p < width; p += 4) {
        inverses[p / 4] = inverse_mod_width(p, width);
        Word* column = columns.data() + static_cast<std::size_t>(p / 4) * blocks;
        for (Index j = 1; j <= cutoff; ++j) {
            const Word bit = ((static_cast<Word>(j) * p) >> shift) & 1;
            column[(j - 1) / 64] |= bit << (63 - (j - 1) % 64);
        }
    }

    const auto block_value = [&](const State& s, Index k) {
        return columns[static_cast<std::size_t>(s.p / 4) * blocks + k] ^
               columns[static_cast<std::size_t>(s.q / 4) * blocks + k] ^
               (s.product_carry ? odd_mask[k] : Word{0});
    };
    const auto less = [&](const State& a, const State& b) {
        for (Index k = 0; k < blocks; ++k) {
            const Word x = block_value(a, k), y = block_value(b, k);
            if (x != y) return x < y;
        }
        return false;
    };

    Index largest = 0, hardest_panels = 0, first_hardest = 0;
    Word states_checked = 0, adjacent_comparisons = 0;
    std::vector<State> states;
    states.reserve(d + 1);
    for (Index n = 1; n < width; n += 8) {
        states.clear();
        for (Index p = 1; p < width; p += 4) {
            const auto q = static_cast<Index>((static_cast<Word>(n) * inverses[p / 4]) % width);
            if (p <= q) {
                const Word product = static_cast<Word>(p) * q;
                states.push_back({p, q, ((product >> shift) & 1) != 0});
            }
        }
        if (states.size() != d + 1) throw std::logic_error("incorrect panel cardinality");
        states_checked += states.size();
        std::sort(states.begin(), states.end(), less);
        Index panel_last = 0;
        for (std::size_t i = 1; i < states.size(); ++i) {
            ++adjacent_comparisons;
            const State& a = states[i - 1];
            const State& b = states[i];
            Index first = 0;
            for (Index k = 0; k < blocks; ++k) {
                const Word diff = block_value(a, k) ^ block_value(b, k);
                if (diff != 0) {
                    first = 64 * k + 1 + static_cast<Index>(std::countl_zero(diff));
                    break;
                }
            }
            if (first == 0) {
                std::cout << "collision L=" << width << " n=" << n << " cutoff=" << cutoff
                          << " (" << a.p << ',' << a.q << "),(" << b.p << ',' << b.q << ")\n";
                return false;
            }
            panel_last = std::max(panel_last, first);
        }
        if (panel_last > largest) {
            largest = panel_last;
            hardest_panels = 0;
            first_hardest = n;
        }
        if (panel_last == largest) ++hardest_panels;
    }
    std::cout << "L=" << width << " panels=" << d << " states=" << states_checked
              << " adjacent=" << adjacent_comparisons
              << " column_bits=" << static_cast<Word>(classes) * cutoff
              << " last=" << largest << " hardest_panels=" << hardest_panels
              << " first_hardest=" << first_hardest << '\n';
    return true;
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 1 || (argc == 2 && std::string_view(argv[1]) == "--help")) {
        std::cout << "Usage: eighth-endpoints WIDTH [WIDTH ...]\n"
                     "Widths are powers of two from 8 through 131072.\n"
                     "Exit 0 for separation, 1 for a collision, 2 for invalid input.\n";
        return argc == 1 ? 2 : 0;
    }
    try {
        for (int i = 1; i < argc; ++i) {
            if (!census(parse_width(argv[i]))) return 1;
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
    return 0;
}
