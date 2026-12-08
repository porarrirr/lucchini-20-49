"""Recover the three candidate conjugation tables from the compact wreath export."""
import argparse
import struct
from pathlib import Path


def solve(columns, value):
    pivots = {}
    for i, column in enumerate(columns):
        coeff = 1 << i
        while column:
            bit = column.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = (column, coeff)
                break
            row, support = pivots[bit]
            column ^= row
            coeff ^= support
    if len(pivots) != len(columns):
        raise ValueError("singular center map")
    coeff = 0
    while value:
        bit = value.bit_length() - 1
        row, support = pivots[bit]
        value ^= row
        coeff ^= support
    return coeff


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    args = parser.parse_args()
    source = args.export.read_bytes()
    if source[:8] != b"CROWN38\0":
        parser.error("wrong export magic")
    n, d, z, *data = (x for x, in struct.iter_unpack("<Q", source[8:]))
    if (n, d, z) != (15360, 3, 35) or len(data) != 127 + n * 41:
        parser.error("unexpected export dimensions")
    cocycle = data[63:127]

    def mul(a, b):
        return (a ^ b) ^ (cocycle[(a % 8) * 8 + b % 8] << 3)

    print("module\n\n@[expose] public section\n\nnamespace Lucchini.ActualG0Data")
    print("def actionRows (i : Fin 3) : Array Nat := match i.val with")
    for i, q in enumerate(data[60:63]):
        a = data[127 + i * n]
        inv = a ^ (cocycle[9 * (a % 8)] << 3)
        point = [data[127 + (j + 3) * n + q] for j in range(38)]
        center = [p >> 3 for p in point[3:]]
        values = []
        for j in range(38):
            x = mul(mul(a, 1 << j), inv)
            if j < 3:
                x ^= point[j]
            if x & 7:
                parser.error("conjugation unexpectedly changes parity")
            values.append(solve(center, x >> 3))
        print(f"  | {i} => #[" + ",".join(map(str, values)) + "]")
    print("  | _ => #[]")
    print("end Lucchini.ActualG0Data")


if __name__ == "__main__":
    main()
