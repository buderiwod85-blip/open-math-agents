"""Check the finite orbit calculation used for the bound 10**1000."""

import json
from pathlib import Path

from check_prime import verify_certificate


def digit_sum(n):
    return sum(int(c) for c in str(n))


def main():
    exponent = 1000
    base = 10**exponent
    target = 121009
    certificate_file = Path(__file__).with_name("prime-1000.json")
    certificate = json.loads(certificate_file.read_text(encoding="utf-8"))
    verify_certificate(certificate, base + target)

    # All offsets below target have a strictly larger successor. A missing
    # successor in this table means that the trajectory overshot the target.
    distances = {target: 0}
    for a in reversed(range(target)):
        b = a + 1 + digit_sum(a)
        if b in distances:
            distances[a] = distances[b] + 1

    entries = [a for a in range(9 * exponent + 1) if (1 + a) % 3]
    missing = [a for a in entries if a not in distances]
    if missing:
        raise ValueError(f"Uncovered offsets: {missing}")
    longest = max(distances[a] for a in entries)
    # Cross-check on the full integers, independently of the offset formula.
    reaches_endpoint = {base + target}
    for a in entries:
        n = base + a
        trail = []
        while n not in reaches_endpoint:
            if n > base + target:
                raise ValueError(f"Forward orbit from offset {a} missed the endpoint")
            trail.append(n)
            n += digit_sum(n)
        reaches_endpoint.update(trail)
    print(f"Verified {len(entries)} entry offsets; all reach 10^{exponent}+{target}.")
    print(f"Replayed {len(reaches_endpoint) - 1} distinct full-integer steps.")
    print(f"Maximum steps after entry: {longest}.")
    print(f"Verified primality of the endpoint using {len(certificate)} ECPP rows.")


if __name__ == "__main__":
    main()
