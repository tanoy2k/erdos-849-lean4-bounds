import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Multiplicity of a value in the half Pascal triangle

`repSet a` is literally the set in the FormalConjectures statement of Erdős Problem 849: the set of
rows `n` for which `n.choose k = a` for some `k ≥ 1` with `2 * k ≤ n`. It counts rows, not
pairs; `multiplicity_eq_ncard_repPairs` proves that the two counts agree for every `a`.
-/

namespace Erdos849

open Nat

/-- Rows of the half Pascal triangle containing `a` (the set in the source statement). -/
def repSet (a : ℕ) : Set ℕ := {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}

/-- Number of rows of the half triangle containing `a`. -/
noncomputable def multiplicity (a : ℕ) : ℕ := (repSet a).ncard

/-- `(n, k)` is an admissible representation of `a`. -/
def Rep (a n k : ℕ) : Prop := 1 ≤ k ∧ 2 * k ≤ n ∧ choose n k = a

/-- Admissible pairs `(n, k)`. -/
def repPairs (a : ℕ) : Set (ℕ × ℕ) := {p | Rep a p.1 p.2}

theorem mem_repSet {a n : ℕ} : n ∈ repSet a ↔ ∃ k, Rep a n k := Iff.rfl

/-- One step to the right increases strictly inside the left half of a row. -/
theorem choose_lt_choose_succ_right {n k : ℕ} (h : 2 * (k + 1) ≤ n) :
    n.choose k < n.choose (k + 1) := by
  have h1 := Nat.choose_succ_right_eq n k
  have h2 : 0 < n.choose k := Nat.choose_pos (by omega)
  have h3 : k + 2 ≤ n - k := by omega
  have h4 : n.choose k * (k + 2) ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ h3
  by_contra hc
  have h5 : n.choose (k + 1) * (k + 1) ≤ n.choose k * (k + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- Rows are strictly increasing on the left half, including the centre. -/
theorem choose_lt_choose_right {n j k : ℕ} (hjk : j < k) (hk : 2 * k ≤ n) :
    n.choose j < n.choose k := by
  induction k, hjk using Nat.le_induction with
  | base => exact choose_lt_choose_succ_right hk
  | succ m _ ih => exact (ih (by omega)).trans (choose_lt_choose_succ_right hk)

theorem choose_le_choose_right {n j k : ℕ} (hjk : j ≤ k) (hk : 2 * k ≤ n) :
    n.choose j ≤ n.choose k := by
  rcases hjk.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (choose_lt_choose_right h hk).le

/-- A row of the half triangle contains each value at most once. -/
theorem Rep.column_unique {a n j k : ℕ} (hj : Rep a n j) (hk : Rep a n k) : j = k := by
  obtain ⟨_, hj2, hj3⟩ := hj
  obtain ⟨_, hk2, hk3⟩ := hk
  rcases lt_trichotomy j k with h | h | h
  · have := choose_lt_choose_right h hk2; omega
  · exact h
  · have := choose_lt_choose_right h hj2; omega

/-- The row index of an admissible representation is at most the value. -/
theorem Rep.row_le {a n k : ℕ} (h : Rep a n k) : n ≤ a := by
  have := choose_le_choose_right h.1 h.2.1
  rw [Nat.choose_one_right, h.2.2] at this
  exact this

/-- Away from column one the row index is strictly smaller than the value. -/
theorem Rep.row_lt {a n k : ℕ} (h : Rep a n k) (hk : 2 ≤ k) : n < a := by
  have := choose_lt_choose_right (show 1 < k by omega) h.2.1
  rw [Nat.choose_one_right, h.2.2] at this
  exact this

theorem repSet_subset_Icc (a : ℕ) : repSet a ⊆ Set.Icc 2 a := by
  intro n hn
  obtain ⟨k, hk⟩ := mem_repSet.1 hn
  have := hk.row_le
  have h1 := hk.1
  have h2 := hk.2.1
  exact ⟨by omega, this⟩

/-- The set in the source statement is finite for every `a`, so `ncard` is a genuine count. -/
theorem repSet_finite (a : ℕ) : (repSet a).Finite :=
  (Set.finite_Icc 2 a).subset (repSet_subset_Icc a)

/-- The unbounded set equals an explicit finite search set. -/
theorem repSet_eq_filter (a : ℕ) :
    repSet a = ↑((Finset.Icc 2 a).filter
      fun n => a ∈ (Finset.Icc 1 (n / 2)).image fun k => n.choose k) := by
  ext n
  simp only [Finset.coe_filter, Finset.mem_image, Finset.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_repSet.1 h
    exact ⟨repSet_subset_Icc a h, k, ⟨hk.1, by have := hk.2.1; omega⟩, hk.2.2⟩
  · rintro ⟨_, k, ⟨h1, h2⟩, h3⟩
    exact ⟨k, h1, by omega, h3⟩

theorem repPairs_image_fst (a : ℕ) : Prod.fst '' repPairs a = repSet a := by
  ext n
  constructor
  · rintro ⟨⟨m, k⟩, h, rfl⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    exact ⟨(n, k), h, rfl⟩

/-- Counting rows is the same as counting admissible pairs `(n, k)`. -/
theorem multiplicity_eq_ncard_repPairs (a : ℕ) : multiplicity a = (repPairs a).ncard := by
  unfold multiplicity
  rw [← repPairs_image_fst]
  apply Set.InjOn.ncard_image
  rintro ⟨n, j⟩ hj ⟨m, k⟩ hk (rfl : n = m)
  have e : j = k := Rep.column_unique hj hk
  rw [e]

/-- Every `a ≥ 2` occurs as `a.choose 1`. -/
theorem rep_self {a : ℕ} (ha : 2 ≤ a) : Rep a a 1 := ⟨le_rfl, by omega, Nat.choose_one_right a⟩

theorem one_le_multiplicity {a : ℕ} (ha : 2 ≤ a) : 1 ≤ multiplicity a :=
  (Set.ncard_pos (repSet_finite a)).2 ⟨a, 1, rep_self ha⟩

/-- The degenerate values `0` and `1` have no admissible representation. -/
theorem multiplicity_eq_zero_iff {a : ℕ} : multiplicity a = 0 ↔ a ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    have := one_le_multiplicity (a := a) (by omega)
    omega
  · intro h
    have : repSet a = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro n hn
      have := repSet_subset_Icc a hn
      have h1 := this.1
      have h2 := this.2
      omega
    rw [multiplicity, this, Set.ncard_empty]

end Erdos849
