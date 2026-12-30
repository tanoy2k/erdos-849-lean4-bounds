# Erdős Problem 849: standalone Lean 4 partial results

Erdős Problem 849 asks whether, for every `t ≥ 1`, some integer `a` has exactly `t` solutions of
`n.choose k = a` with `1 ≤ k ≤ n / 2`. **The problem is open and this package does not settle it.**

It proves in Lean 4 (toolchain `v4.37.1`, mathlib `v4.37.1`):

| Result | Lean theorem |
|---|---|
| The source statement for `1 ≤ t ≤ 4` (witnesses 2, 6, 120, 3003) | `erdos_849_of_le_four` |
| Infinitely many `a` of multiplicity exactly 1 (all primes) | `infinite_multiplicity_eq_one` |
| Infinitely many `a` of multiplicity exactly 2 (`p.choose 2`, `p ≥ 5` prime) | `infinite_multiplicity_eq_two` |
| Infinitely many `a` of multiplicity at least 3 (Fibonacci family) | `infinite_three_le_multiplicity` |
| `multiplicity a ≤ r` if a prime `p ∣ a` has `a ≤ p.choose r` (`≤ r - 1` if `a < p.choose r`) | `multiplicity_le_of_prime_dvd`, `multiplicity_le_pred_of_prime_dvd` |
| `multiplicity (m * p) = 1` for `p` prime, `1 ≤ m`, `2m + 1 < p` | `multiplicity_mul_prime` |
| `multiplicity (p.choose 3) = 2` for `p ≥ 7` prime | `multiplicity_prime_choose_three` |
| `multiplicity (p.choose k) ≤ k` for `p` prime, `1 ≤ k`, `2k ≤ p` | `multiplicity_prime_row_le` |
| `a < (2K).choose K` implies `multiplicity a ≤ K - 1` | `multiplicity_le_of_cutoff` |
| `16 ^ t ≤ 4 t a²` for `a ≥ 2` of multiplicity `t` | `sixteen_pow_multiplicity_le` |
| `multiplicity a ≤ log₂ a` for `a ≥ 1` | `multiplicity_le_log` |

## Scope

- The witnesses, the logarithmic bound (Singmaster 1971) and the Fibonacci family (Lind,
  Singmaster) are classical. No new mathematical record is claimed; the contribution is the
  kernel-checked, reusable formalization.
- For the Fibonacci family only the lower bound 3 is proved, not exact multiplicity.
- The source set counts rows `n`. `multiplicity_eq_ncard_repPairs` shows this equals the number of
  pairs `(n, k)`. For `a ≤ 1` the set is empty (`multiplicity_eq_zero_iff`).

## Modules

- `Erdos849/Multiplicity.lean`: definitions, row monotonicity, finiteness, rows versus pairs.
- `Erdos849/SliceBounds.lean`: column monotonicity, brackets, central cutoff, quantitative bounds.
- `Erdos849/ExactValues.lean`: complete classifications for 2, 6, 120, 3003.
- `Erdos849/Structural.lean`: prime-divisor cutoffs, prime rows and the infinite exact families.
- `Erdos849/Collisions.lean`: the infinite family of multiplicity at least three.

## Verify

```bash
lake exe cache get && lake build
lake env lean Audit.lean
```

Prepared by Fabio Italiano with AI-assisted formalization. MIT License (`LICENSE`);
`formal-conjecture.lean` is a reference copy from FormalConjectures (Apache 2.0) and is not built.
