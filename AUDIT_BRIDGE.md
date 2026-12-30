# Audit bridge: Erdős Problem 849 (partial)

Status: PARTIAL. The unrestricted statement is open and not claimed.

## Source statement

`formal-conjecture.lean` asks for, for all `t ≥ 1`, some `a : ℕ` with
`{n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}.ncard = t`.
`erdos_849_of_le_four` has this same statement with the one added hypothesis `t ≤ 4`; the set is
written out in the theorem, not hidden behind a definition.

Conventions checked:

| Point | Resolution |
|---|---|
| The set counts rows `n`, not pairs | `multiplicity_eq_ncard_repPairs`: both counts agree for every `a` |
| `ncard` of an infinite set is 0 | `repSet_finite`: the set is finite for every `a` |
| Degenerate values | `multiplicity_eq_zero_iff`: multiplicity is 0 exactly when `a ≤ 1` (empty set) |
| Central entry | `n = 2 * k` is included, as in the source |

## Theorem to mathematics

All names are in namespace `Erdos849`; `m(a)` is the multiplicity.

| Lean theorem | Mathematical statement | Main step |
|---|---|---|
| `choose_lt_choose_right` | `C(n,j) < C(n,k)` for `j < k`, `2k ≤ n` | `C(n,k+1)(k+1) = C(n,k)(n-k)` |
| `Rep.row_le`, `Rep.row_lt` | `n ≤ a`; `n < a` if `k ≥ 2` | compare with `C(n,1)` |
| `repSet_eq_filter` | the unbounded set equals a finite search set | `Rep.row_le` |
| `choose_lt_choose_left`, `Rep.row_unique` | strict growth and uniqueness on column `k ≥ 1` | Pascal |
| `not_rep_of_bracket` | `C(m,k) < a < C(m+1,k)` excludes column `k` | monotonicity |
| `Rep.column_lt` | `a < C(2K,K)` implies `k < K` | central monotonicity |
| `multiplicity_le_of_cutoff` | `a < C(2K,K)` implies `m(a) ≤ K-1` | injection into columns |
| `centralBinom_multiplicity_le` | `C(2t,t) ≤ a` for `t = m(a)`, `a ≥ 1` | previous row |
| `sixteen_pow_le` | `16^k ≤ 4k C(2k,k)²` for `k ≥ 1` | recurrence and `(2k+1)² ≥ 4k(k+1)` |
| `sixteen_pow_multiplicity_le` | `16^t ≤ 4 t a²` for `t = m(a)`, `a ≥ 2` | two previous rows |
| `multiplicity_le_log` | `m(a) ≤ log₂ a` for `a ≥ 1` | `2^t ≤ C(2t,t)` |
| `rep_two_iff`, `rep_six_iff`, `rep_120_iff`, `rep_3003_iff` | full lists of pairs | table below |
| `multiplicity_two`, `multiplicity_six`, `multiplicity_120`, `multiplicity_3003` | `m(2)=1`, `m(6)=2`, `m(120)=3`, `m(3003)=4` | classifications |
| `erdos_849_of_le_four` | the source statement for `t ≤ 4` | classifications |
| `Rep.prime_le_row` | `p` prime, `p ∣ C(n,k)` implies `p ≤ n` | `C(n,k) ∣ n!` |
| `multiplicity_prime` | `m(p) = 1` for `p` prime | `p ≤ n ≤ p` |
| `Rep.column_le_of_le_row` | `m ≤ n`, `a ≤ C(m,r)` imply `k ≤ r` | `C(m,r) ≤ C(n,r) < C(n,k)` if `r < k`, compared in row `n` |
| `Rep.eq_of_le_row` | same hypotheses and `k = r` give `n = m`, `a = C(m,r)` | column uniqueness |
| `Rep.column_le_of_prime_dvd`, `Rep.eq_of_prime_dvd` | `p` prime, `p ∣ a`, `a ≤ C(p,r)`: `k ≤ r`; if `k = r` then `n = p`, `a = C(p,r)` | `p ≤ n` from `Rep.prime_le_row` |
| `Rep.column_lt_of_prime_dvd` | `p` prime, `p ∣ a`, `a < C(p,r)` imply `k < r` | equality case excluded |
| `multiplicity_le_of_prime_dvd`, `multiplicity_le_pred_of_prime_dvd` | `m(a) ≤ r`, resp. `m(a) ≤ r - 1` | injection into columns |
| `multiplicity_mul_prime` | `m(mp) = 1` for `p` prime, `1 ≤ m`, `2m+1 < p` | `mp < C(p,2)` |
| `prime_choose_three_ne_choose_two` | `C(m,2) ≠ C(p,3)` for `p ≥ 7` prime, `m ≥ 2` | `3m(m-1) = p(p-1)(p-2)`; `p ∣ m` or `p ∣ m-1`, both impossible by size |
| `multiplicity_prime_choose_three` | `m(C(p,3)) = 2` for `p ≥ 7` prime | columns `≤ 3`, column 2 excluded |
| `multiplicity_prime_row_le` | `m(C(p,k)) ≤ k` for `p` prime, `1 ≤ k`, `2k ≤ p` | rows `≥ p`, so columns `≤ k` |
| `multiplicity_prime_choose_two` | `m(C(p,2)) = 2` for `p ≥ 5` prime | previous row and `C(a,1)` |
| `infinite_multiplicity_eq_one`, `infinite_multiplicity_eq_two` | `m(a) = 1`, `m(a) = 2` infinitely often | Euclid |
| `three_le_multiplicity_of_norm` | if `u ≥ 1`, `v² = uv + u² + 1` then `m(C((u+v)(u+2v), u(u+2v))) ≥ 3` | `C(n,k) = C(n-1,k+1)` |
| `infinite_three_le_multiplicity` | `m(a) ≥ 3` infinitely often | `(u,v) ↦ (u+v,u+2v)` from `(1,2)` |

## Certificates

**No Python or external certificate is used.** All numerical checks are in Lean:

| Value | Cutoff | Exact hits | Brackets |
|---|---|---|---|
| 2 | `C(4,2)=6` | `(2,1)` | none |
| 6 | `C(6,3)=20` | `(6,1)`, `(4,2)` | none |
| 120 | `C(10,5)=252` | `(120,1)`, `(16,2)`, `(10,3)` | `k=4`: 70 < 120 < 126 |
| 3003 | `C(14,7)=3432` | `(3003,1)`, `(78,2)`, `(15,5)`, `(14,6)` | `k=3`: 2925 < 3003 < 3276; `k=4`: 2380 < 3003 < 3060 |

## External Theorems Ledger

**Zero external theorems used** outside Lean and mathlib; no unformalized result is assumed.

Ordinary mathlib facts used, all kernel-checked: Pascal's rule, `choose_succ_right_eq`,
`choose_mul_succ_eq`, `choose_mul_factorial_mul_factorial`, `succ_mul_centralBinom_succ`,
`centralBinom_strictMono`, `Prime.dvd_factorial`, `Prime.dvd_choose_self`,
`exists_infinite_primes`, `Prime.dvd_mul`, and finite cardinality lemmas for `Set.ncard`.

## Audit evidence

See `BUILD_EVIDENCE.txt` and `axioms.txt`. All 77 theorems use at most `propext`,
`Classical.choice` and `Quot.sound`. A source scan for `sorry`, `admit`, `native_decide`, `axiom`,
`unsafe`, `implemented_by`, `ofReduceBool` and `set_option` found nothing in the built modules.

## Remaining gaps

- No `t ≥ 5` is treated.
- Infinitude is not shown for exact multiplicity 3 or 4.
- The cold build recompiled every module of this package, in a fresh copy of the sources, against
  prebuilt mathlib binaries at the pinned revision. mathlib was not rebuilt, and a fresh dependency
  download (`lake exe cache get`) was **not** tested.

## Later audit pass (separate from the evidence above)

- Isolated cold build repeated with a 130 second limit: **timed out** (exit 142) after compiling
  Multiplicity, SliceBounds, ExactValues and Structural; Collisions and the root file were not reached.
  This is not a second successful build; `BUILD_EVIDENCE.txt` records the earlier complete one.
- `#print axioms` on the theorems of those four modules, using existing compiled files: exit 142,
  0 theorems reported, axioms seen: . The 4 theorems in Collisions were not rechecked.
- Sources match the recorded hashes; 77 theorems in 5 modules; all 9 dependency revisions match.
