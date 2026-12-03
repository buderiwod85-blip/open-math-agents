// g++ -O3 -std=c++17 verify.cpp -o verify
// Usage: verify [inclusive upper bound, at most 1000000000]
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint32_t;
using Wide = std::uint64_t;

U digit_sum(Wide x) {
    U sum = 0;
    while (x) {
        sum += x % 10;
        x /= 10;
    }
    return sum;
}

bool trial_prime(Wide x) {
    if (x < 2 || x % 2 == 0) return x == 2;
    for (Wide d = 3; d <= x / d; d += 2)
        if (x % d == 0) return false;
    return true;
}

struct Result {
    U steps;
    Wide prime;
};

Result direct(Wide start) {
    U steps = 0;
    while (!trial_prime(start)) {
        start += digit_sum(start);
        ++steps;
        if (steps >= 1000000) throw std::runtime_error("forward check limit");
    }
    return {steps, start};
}

std::vector<U> base_primes(U bound) {
    std::vector<U> primes;
    for (U d = 2; Wide(d) * d <= bound; ++d)
        if (trial_prime(d)) primes.push_back(d);
    return primes;
}

int main(int argc, char** argv) {
    const Wide requested = argc > 1 ? std::stoull(argv[1]) : 1000000000;
    if (requested < 1 || requested > 1000000000 || argc > 2) return 2;
    const U bound = static_cast<U>(requested);
    const auto begin = std::chrono::steady_clock::now();
    const auto primes = base_primes(bound);
    // A start <= 10^9 advances by at most 81. No later value needed for a
    // recurrence can have been overwritten in this 128-entry circular buffer.
    std::array<Result, 128> future{};
    for (U n = bound + 1; n <= bound + 81; ++n)
        if (n % 3) future[n % future.size()] = direct(n);

    std::array<U, 10000> digits{};
    for (U i = 1; i < digits.size(); ++i) digits[i] = digits[i / 10] + i % 10;
    constexpr U block_size = 1 << 19;
    std::vector<unsigned char> composite(block_size);
    Wide tested = 0, prime_starts = 0, cross_checked = 0, ties = 0;
    U max_steps = 0, witness = 0;
    Wide endpoint = 0;
    for (U high = bound; high >= 1;) {
        U low = high >= block_size ? high - block_size + 1 : 1;
        std::fill(composite.begin(), composite.begin() + high - low + 1, 0);
        if (low == 1) composite[0] = 1;
        for (U p : primes) {
            if (Wide(p) * p > high) break;
            U first = std::max(p*p, ((low + p - 1) / p) * p);
            for (U j = first; j <= high; j += p) composite[j - low] = 1;
        }
        for (U n = high; n >= low; --n) {
            if (n % 3 == 0) continue;
            ++tested;
            Result result{0, n};
            if (composite[n - low]) {
                U upper = n / 10000;
                U next = n + digits[n % 10000] + digits[upper % 10000] + digits[upper / 10000];
                // The digit sum is n (mod 3), so the successor is also eligible.
                result = future[next % future.size()];
                ++result.steps;
            } else {
                ++prime_starts;
            }
            future[n % future.size()] = result;
            if (result.steps >= max_steps) {
                if (result.steps > max_steps) ties = 0;
                ++ties;
                max_steps = result.steps;
                witness = n;  // descending scan retains the smallest maximizer
                endpoint = result.prime;
            }
            if (n <= 100000) {
                Result check = direct(n);
                if (check.steps != result.steps || check.prime != result.prime)
                    throw std::runtime_error("forward and backward results disagree");
                ++cross_checked;
            }
        }
        high = low - 1;
    }
    Result check = direct(witness);
    if (check.steps != max_steps || check.prime != endpoint || tested != bound - bound/3)
        throw std::runtime_error("record or coverage check failed");
    std::cout << "{\n"
              << "  \"inclusive_bound\": " << bound << ",\n"
              << "  \"nonmultiples_of_three_verified\": " << tested << ",\n"
              << "  \"prime_starts\": " << prime_starts << ",\n"
              << "  \"max_steps_to_first_prime\": " << max_steps << ",\n"
              << "  \"smallest_maximizer\": " << witness << ",\n"
              << "  \"number_of_maximizers\": " << ties << ",\n"
              << "  \"first_prime_from_smallest_maximizer\": " << endpoint << ",\n"
              << "  \"record_directly_cross_checked\": true,\n"
              << "  \"small_range_independent_cross_checks\": " << cross_checked << ",\n"
              << "  \"elapsed_seconds\": "
              << std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count()
              << "\n}\n";
}
