import Erdos849.ExactValues
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Prime rows

A prime dividing `n.choose k` is at most `n`. Hence prime values have multiplicity one, the value
`p.choose k` on a prime row has multiplicity at most `k`, and `p.choose 2` has multiplicity exactly
two for every prime `p ≥ 5`, as does `p.choose 3` for every prime `p ≥ 7`. So multiplicities one and two are each attained infinitely often.
-/

namespace Erdos849

open Nat

/-- A prime divisor of a represented value is at most the row index. -/
theorem Rep.prime_le_row {a n k p : ℕ} (h : Rep a n k) (hp : p.Prime) (hpa : p ∣ a) : p ≤ n := by
  have hkn : k ≤ n := by have := h.2.1; omega
  rw [← h.2.2] at hpa
  have h1 : n.choose k ∣ n ! := by
    rw [← Nat.choose_mul_factorial_mul_factorial hkn, mul_assoc]
    exact Dvd.intro _ rfl
  exact (Nat.Prime.dvd_factorial hp).1 (hpa.trans h1)

/-- The only representation of a prime `p` is `p.choose 1`. -/
theorem rep_prime_iff {p : ℕ} (hp : p.Prime) (n k : ℕ) : Rep p n k ↔ (n = p ∧ k = 1) := by
  constructor
  · intro h
    have h1 := h.prime_le_row hp dvd_rfl
    have h2 := h.1
    by_cases hk : 2 ≤ k
    · have := h.row_lt hk; omega
    · have := h.row_le; omega
  · rintro ⟨rfl, rfl⟩
    exact rep_self hp.two_le

/-- Every prime has multiplicity one. -/
theorem multiplicity_prime {p : ℕ} (hp : p.Prime) : multiplicity p = 1 := by
  have : repSet p = {p} := by
    ext n; simp [mem_repSet, rep_prime_iff hp]
  rw [multiplicity, this, Set.ncard_singleton]

/-- On a prime row, a representation of `p.choose k` uses a column at most `k`. -/
theorem Rep.column_le_of_prime_row {p n j k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : 2 * k ≤ p)
    (h : Rep (p.choose k) n j) : j ≤ k := by
  have hn : p ≤ n := h.prime_le_row hp (hp.dvd_choose_self (by omega) (by omega))
  by_contra hc
  have h1 := choose_lt_choose_right (show k < j by omega) h.2.1
  have h2 : p.choose k ≤ n.choose k := Nat.choose_le_choose k hn
  have h3 := h.2.2
  omega

/-- The value `p.choose k` on a prime row has multiplicity at most `k`. -/
theorem multiplicity_prime_row_le {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : 2 * k ≤ p) :
    multiplicity (p.choose k) ≤ k := by
  have := multiplicity_le_card (a := p.choose k) (Finset.Icc 1 k)
    (fun n j h => Finset.mem_Icc.2 ⟨h.1, h.column_le_of_prime_row hp hk hkp⟩)
  simpa using this

/-- For `2 ≤ k` and `2 * k ≤ n`, the value `n.choose k` has multiplicity at least two. -/
theorem two_le_multiplicity {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    2 ≤ multiplicity (n.choose k) := by
  have h : Rep (n.choose k) n k := ⟨by omega, hkn, rfl⟩
  have hlt := h.row_lt hk
  rw [← Set.ncard_pair hlt.ne]
  apply Set.ncard_le_ncard _ (repSet_finite _)
  rintro m (rfl | rfl)
  · exact ⟨k, h⟩
  · exact ⟨1, rep_self (by omega)⟩

/-- For every prime `p ≥ 5`, the triangular number `p.choose 2` has multiplicity exactly two. -/
theorem multiplicity_prime_choose_two {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    multiplicity (p.choose 2) = 2 :=
  le_antisymm (multiplicity_prime_row_le hp (by omega) (by omega))
    (two_le_multiplicity le_rfl (by omega))

/-! ### Inverse cutoff from a prime divisor

The value `a` itself need not lie on a prime row: any prime `p ∣ a` with `a ≤ p.choose r` confines
all representations to columns at most `r`.
-/

/-- Row-bound cutoff: if the row is at least `m` and `a ≤ m.choose r`, the column is at most `r`. -/
theorem Rep.column_le_of_le_row {a m n k r : ℕ} (h : Rep a n k) (hmn : m ≤ n)
    (ha : a ≤ m.choose r) : k ≤ r := by
  by_contra hc
  have h1 := choose_lt_choose_right (show r < k by omega) h.2.1
  have h2 : m.choose r ≤ n.choose r := Nat.choose_le_choose r hmn
  have h3 := h.2.2
  omega

/-- Rigidity at the boundary column of `Rep.column_le_of_le_row`. -/
theorem Rep.eq_of_le_row {a m n r : ℕ} (h : Rep a n r) (hmn : m ≤ n)
    (ha : a ≤ m.choose r) : n = m ∧ a = m.choose r := by
  have h1 : m.choose r ≤ n.choose r := Nat.choose_le_choose r hmn
  have h2 : 0 < n.choose r := Nat.choose_pos (by have := h.2.1; omega)
  have h3 := h.2.2
  have h4 : r ≤ m := Nat.choose_ne_zero_iff.1 (by omega)
  have h5 : m.choose r = a := by omega
  exact ⟨h.eq_of_hit h4 h5, h5.symm⟩

/-- Inverse cutoff: if a prime `p` divides `a` and `a ≤ p.choose r`, all columns are at most `r`. -/
theorem Rep.column_le_of_prime_dvd {a n k p r : ℕ} (h : Rep a n k) (hp : p.Prime) (hpa : p ∣ a)
    (ha : a ≤ p.choose r) : k ≤ r :=
  h.column_le_of_le_row (h.prime_le_row hp hpa) ha

/-- At the boundary column `r` the representation is `(p, r)` and `a = p.choose r`. -/
theorem Rep.eq_of_prime_dvd {a n p r : ℕ} (h : Rep a n r) (hp : p.Prime) (hpa : p ∣ a)
    (ha : a ≤ p.choose r) : n = p ∧ a = p.choose r :=
  h.eq_of_le_row (h.prime_le_row hp hpa) ha

/-- Strict inverse cutoff. -/
theorem Rep.column_lt_of_prime_dvd {a n k p r : ℕ} (h : Rep a n k) (hp : p.Prime) (hpa : p ∣ a)
    (ha : a < p.choose r) : k < r := by
  refine lt_of_le_of_ne (h.column_le_of_prime_dvd hp hpa ha.le) ?_
  rintro rfl
  exact ha.ne (h.eq_of_prime_dvd hp hpa ha.le).2

/-- If a prime `p` divides `a` and `a ≤ p.choose r`, then `a` has multiplicity at most `r`. -/
theorem multiplicity_le_of_prime_dvd {a p r : ℕ} (hp : p.Prime) (hpa : p ∣ a)
    (ha : a ≤ p.choose r) : multiplicity a ≤ r := by
  have := multiplicity_le_card (a := a) (Finset.Icc 1 r)
    (fun n k h => Finset.mem_Icc.2 ⟨h.1, h.column_le_of_prime_dvd hp hpa ha⟩)
  simpa using this

/-- If a prime `p` divides `a` and `a < p.choose r`, then `a` has multiplicity at most `r - 1`. -/
theorem multiplicity_le_pred_of_prime_dvd {a p r : ℕ} (hp : p.Prime) (hpa : p ∣ a)
    (ha : a < p.choose r) : multiplicity a ≤ r - 1 := by
  have := multiplicity_le_card (a := a) (Finset.Ico 1 r)
    (fun n k h => Finset.mem_Ico.2 ⟨h.1, h.column_lt_of_prime_dvd hp hpa ha⟩)
  simpa using this

/-- Multiples `m * p` of a prime `p` with `1 ≤ m` and `2 * m + 1 < p` have multiplicity one. -/
theorem multiplicity_mul_prime {m p : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hmp : 2 * m + 1 < p) :
    multiplicity (m * p) = 1 := by
  have hc : p.choose 2 * 2 = p * (p - 1) := by
    simpa using Nat.choose_succ_right_eq p 1
  have h1 : p * (2 * m) < p * (p - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  have h2 : p * (2 * m) = m * p * 2 := by ring
  have h3 : 1 * p ≤ m * p := Nat.mul_le_mul_right p hm
  exact le_antisymm
    (multiplicity_le_pred_of_prime_dvd (r := 2) hp (Nat.dvd_mul_left p m) (by omega))
    (one_le_multiplicity (by omega))

/-! ### Column three on a prime row -/

/-- For a prime `p ≥ 7`, the value `p.choose 3` is not a triangular number `m.choose 2`, `m ≥ 2`. -/
theorem prime_choose_three_ne_choose_two {p m : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hm : 2 ≤ m) :
    m.choose 2 ≠ p.choose 3 := by
  intro heq
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  have e1 : (s + 1).choose 2 * 2 = (s + 1) * s := by
    simpa using Nat.choose_succ_right_eq (s + 1) 1
  have e2 : (q + 2).choose 2 * 2 = (q + 2) * (q + 1) := by
    simpa using Nat.choose_succ_right_eq (q + 2) 1
  have e3 : (q + 2).choose 3 * 3 = (q + 2).choose 2 * q := by
    simpa using Nat.choose_succ_right_eq (q + 2) 2
  have key : 3 * ((s + 1) * s) = (q + 2) * ((q + 1) * q) := by
    rw [← e1, heq]
    linear_combination 2 * e3 + q * e2
  have hq : (q + 1) * q = (q + 2) * (q - 1) + 2 := by
    obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hd : q + 2 ∣ 3 * ((s + 1) * s) := key ▸ Nat.dvd_mul_right _ _
  rcases (Nat.Prime.dvd_mul hp).1 hd with h3 | hd
  · have := Nat.le_of_dvd (by omega) h3
    omega
  rcases (Nat.Prime.dvd_mul hp).1 hd with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- `m = p * t`
    have k1 : 3 * t * s = (q + 1) * q := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← key, ht]; ring
    have k2 : (q + 2) * (3 * t * t) = (q + 2) * (q - 1) + (3 * t + 2) := by
      have : 3 * t * (s + 1) = (q + 2) * (3 * t * t) := by rw [ht]; ring
      rw [← this, mul_add, k1, hq]; ring
    have k3 : q + 2 ∣ 3 * t + 2 :=
      (Nat.dvd_add_right (Nat.dvd_mul_right (q + 2) (q - 1))).1 (k2 ▸ Nat.dvd_mul_right _ _)
    have k4 := Nat.le_of_dvd (by omega) k3
    have k5 : 2 ≤ t := by omega
    have k6 : (q + 2) * 2 ≤ (q + 2) * t := Nat.mul_le_mul_left _ k5
    have k7 : q * s ≤ 3 * t * s := Nat.mul_le_mul_right _ (by omega)
    have k8 : q * (q + 2) ≤ q * s := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · -- `m = p * t + 1`
    have k1 : 3 * t * (s + 1) = (q + 1) * q := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← key, ht]; ring
    obtain ⟨c, rfl⟩ : ∃ c, t = c + 1 := by
      refine ⟨t - 1, ?_⟩
      have : t ≠ 0 := by rintro rfl; simp at ht; omega
      omega
    have k2 : (q + 2) * (q - 1) = (q + 2) * (3 * (c + 1) * (c + 1)) + (3 * c + 1) := by
      have : 3 * (c + 1) * (s + 1) = (q + 2) * (3 * (c + 1) * (c + 1)) + (3 * c + 1) + 2 := by
        rw [ht]; ring
      omega
    have k3 : q + 2 ∣ 3 * c + 1 :=
      (Nat.dvd_add_right (Nat.dvd_mul_right (q + 2) (3 * (c + 1) * (c + 1)))).1
        (k2 ▸ Nat.dvd_mul_right _ _)
    have k4 := Nat.le_of_dvd (by omega) k3
    have k5 : (q + 2) * 1 ≤ (q + 2) * (c + 1) := Nat.mul_le_mul_left _ (by omega)
    have k6 : (q + 2) * (q + 2) ≤ 3 * (c + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-- For every prime `p ≥ 7`, the value `p.choose 3` has multiplicity exactly two. -/
theorem multiplicity_prime_choose_three {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    multiplicity (p.choose 3) = 2 := by
  apply le_antisymm _ (two_le_multiplicity (by omega) (by omega))
  refine multiplicity_le_card (a := p.choose 3) {1, 3} fun n k h => ?_
  have h1 := h.1
  have h3 := h.column_le_of_prime_row hp (by omega) (by omega)
  have h2 : k ≠ 2 := by
    rintro rfl
    exact prime_choose_three_ne_choose_two hp h7 (by have := h.2.1; omega) h.2.2
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Infinitely many values have multiplicity exactly one. -/
theorem infinite_multiplicity_eq_one : {a : ℕ | multiplicity a = 1}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  exact ⟨p, multiplicity_prime hp, by omega⟩

/-- Infinitely many values have multiplicity exactly two. -/
theorem infinite_multiplicity_eq_two : {a : ℕ | multiplicity a = 2}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 5)
  refine ⟨p.choose 2, multiplicity_prime_choose_two hp (by omega), ?_⟩
  have h : Rep (p.choose 2) p 2 := ⟨by omega, by omega, rfl⟩
  have := h.row_le
  omega

end Erdos849
