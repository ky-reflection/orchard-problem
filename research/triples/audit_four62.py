"""Check the two supplementary local price columns against the ear rows.

This table has no separate population conclusion. Its columns use the
same local inequalities as rays65, with four units per retained mark.
"""

from pathlib import Path

from rays65 import verify_table


if __name__ == "__main__":
    prices = verify_table(Path(__file__).with_name("four62.csv"), ((53, 8), (48, 8)))
    for column, values in prices.items():
        print(column, *values)
