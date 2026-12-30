import Erdos849.Multiplicity
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log

/-!
# Column certificates and the central cutoff

On a fixed column `k ≥ 1` the binomial coefficient is strictly increasing in the row, so one exact
hit or one pair of bracketing rows settles the whole column. Columns `k ≥ K` are excluded at once
when `(2 * K).choose K > a`.
-/

namespace Erdos849

open Nat

/-- Strict growth down a column. -/
theorem choose_lt_choose_left {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m < n) :
    m.choose k < n.choose k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : (m + 1).choose (j + 1) ≤ n.choose (j + 1) := Nat.choose_le_choose _ hmn
  have h2 := Nat.choose_succ_succ' m j
  have h3 : 0 < m.choose j := Nat.choose_pos (by omega)
  omega

/-- The column map `n ↦ n.choose k` is strictly monotone on `n ≥ k`. -/
theorem strictMonoOn_choose_column {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun n => n.choose k) (Set.Ici k) :=
  fun _ hm _ _ hmn => choose_lt_choose_left hk hm hmn

/-- A column contains each value at most once. -/
theorem Rep.row_unique {a m n k : ℕ} (hm : Rep a m k) (hn : Rep a n k) : m = n := by
  have h1 := hm.1
  have h2 := hm.2.1
  have h3 := hn.2.1
  exact (strictMonoOn_choose_column h1).injOn (show k ≤ m by omega) (show k ≤ n by omega)
    (hm.2.2.trans hn.2.2.symm)

/-- An exact hit identifies the row. -/
theorem Rep.eq_of_hit {a m n k : ℕ} (h : Rep a n k) (hkm : k ≤ m) (hit : m.choose k = a) :
    n = m :=
  (strictMonoOn_choose_column h.1).injOn (show k ≤ n by have := h.2.1; omega) hkm
    (h.2.2.trans hit.symm)

/-- Two consecutive bracketing rows exclude a whole column. -/
theorem not_rep_of_bracket {a m k : ℕ} (h1 : m.choose k < a) (h2 : a < (m + 1).choose k)
    (n : ℕ) : ¬ Rep a n k := by
  rintro ⟨_, _, h⟩
  rcases Nat.lt_or_ge m n with hmn | hmn
  · have := Nat.choose_le_choose k (show m + 1 ≤ n from hmn); omega
  · have := Nat.choose_le_choose k hmn; omega

/-- A representation in column `k` forces the central value of every column `K ≤ k` below `a`. -/
theorem Rep.centralBinom_le {a n k K : ℕ} (h : Rep a n k) (hK : K ≤ k) :
    centralBinom K ≤ a := by
  calc centralBinom K ≤ centralBinom k := Nat.centralBinom_strictMono.monotone hK
    _ = (2 * k).choose k := Nat.centralBinom_eq_two_mul_choose k
    _ ≤ n.choose k := Nat.choose_le_choose k h.2.1
    _ = a := h.2.2

/-- Central cutoff: if `(2 * K).choose K > a`, all representations lie in columns `k < K`. -/
theorem Rep.column_lt {a n k K : ℕ} (h : Rep a n k) (hK : a < (2 * K).choose K) : k < K := by
  by_contra hc
  have := h.centralBinom_le (K := K) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose] at this
  omega

/-- If all representations use columns in `S`, the multiplicity is at most `S.card`. -/
theorem multiplicity_le_card {a : ℕ} (S : Finset ℕ) (h : ∀ n k, Rep a n k → k ∈ S) :
    multiplicity a ≤ S.card := by
  rw [multiplicity_eq_ncard_repPairs, ← Set.ncard_coe_finset S]
  refine Set.ncard_le_ncard_of_injOn Prod.snd (fun p hp => h p.1 p.2 hp) ?_ S.finite_toSet
  rintro ⟨m, j⟩ hj ⟨n, k⟩ hk (rfl : j = k)
  have e : m = n := Rep.row_unique hj hk
  rw [e]

/-- Slice count: `a < (2 * K).choose K` implies `multiplicity a ≤ K - 1`. -/
theorem multiplicity_le_of_cutoff {a K : ℕ} (hK : a < (2 * K).choose K) :
    multiplicity a ≤ K - 1 := by
  have := multiplicity_le_card (a := a) (Finset.Ico 1 K)
    (fun n k h => Finset.mem_Ico.2 ⟨h.1, h.column_lt hK⟩)
  simpa using this

/-- A value of multiplicity `t` is at least the `t`-th central binomial coefficient. -/
theorem centralBinom_multiplicity_le {a : ℕ} (ha : 1 ≤ a) :
    centralBinom (multiplicity a) ≤ a := by
  by_contra hc
  rw [Nat.centralBinom_eq_two_mul_choose] at hc
  have h := multiplicity_le_of_cutoff (a := a) (K := multiplicity a) (by omega)
  have h0 : multiplicity a = 0 := by omega
  rw [h0] at hc
  simp at hc
  omega

/-- Elementary squared lower bound for central binomial coefficients. -/
theorem sixteen_pow_le {k : ℕ} (hk : 1 ≤ k) : 16 ^ k ≤ 4 * k * centralBinom k ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hr := Nat.succ_mul_centralBinom_succ k
    set c := centralBinom k
    set d := centralBinom (k + 1)
    have h1 : (k + 1) * 16 ^ (k + 1) ≤ (k + 1) * (4 * (k + 1) * d ^ 2) := by
      calc (k + 1) * 16 ^ (k + 1) = 16 * (k + 1) * 16 ^ k := by ring
        _ ≤ 16 * (k + 1) * (4 * k * c ^ 2) := Nat.mul_le_mul_left _ ih
        _ = 16 * (4 * k * (k + 1)) * c ^ 2 := by ring
        _ ≤ 16 * (2 * k + 1) ^ 2 * c ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))
        _ = 4 * (2 * (2 * k + 1) * c) ^ 2 := by ring
        _ = 4 * ((k + 1) * d) ^ 2 := by rw [hr]
        _ = (k + 1) * (4 * (k + 1) * d ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)

/-- Quantitative bound: a value `a ≥ 2` of multiplicity `t` satisfies `16 ^ t ≤ 4 * t * a ^ 2`. -/
theorem sixteen_pow_multiplicity_le {a : ℕ} (ha : 2 ≤ a) :
    16 ^ multiplicity a ≤ 4 * multiplicity a * a ^ 2 :=
  (sixteen_pow_le (one_le_multiplicity ha)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (centralBinom_multiplicity_le (by omega)) 2))

/-- The multiplicity is at most the binary logarithm. -/
theorem multiplicity_le_log {a : ℕ} (ha : 1 ≤ a) : multiplicity a ≤ Nat.log 2 a := by
  apply Nat.le_log_of_pow_le (by omega)
  refine le_trans ?_ (centralBinom_multiplicity_le ha)
  generalize multiplicity a = t
  induction t with
  | zero => simp
  | succ t ih =>
    have hr := Nat.succ_mul_centralBinom_succ t
    have : (t + 1) * 2 ^ (t + 1) ≤ (t + 1) * centralBinom (t + 1) := by
      rw [hr, pow_succ]
      nlinarith [Nat.zero_le (t * centralBinom t)]
    exact Nat.le_of_mul_le_mul_left this (by omega)

end Erdos849
