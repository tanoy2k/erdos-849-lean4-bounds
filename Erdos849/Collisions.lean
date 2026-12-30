import Erdos849.Structural
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An infinite family with multiplicity at least three

If `v ^ 2 = u * v + u ^ 2 + 1` then, with `n = (u + v) * (u + 2 * v)` and `k = u * (u + 2 * v)`,
`n.choose k = (n - 1).choose (k + 1)`. The map `(u, v) ↦ (u + v, u + 2 * v)` preserves the equation;
starting from `(1, 2)` it runs through consecutive Fibonacci numbers. This is a lower bound on
the multiplicity only: exact multiplicity three is not claimed for these values.
-/

namespace Erdos849

open Nat

/-- Criterion for the collision `(m + 1).choose k = m.choose (k + 1)`. -/
theorem collision_of_eq {m k r : ℕ} (hr : m = k + 1 + r)
    (h : (m + 1) * (k + 1) = (r + 2) * (r + 1)) :
    (m + 1).choose k = m.choose (k + 1) := by
  have h1 := Nat.choose_mul_succ_eq m k
  have h2 := Nat.choose_succ_right_eq m k
  rw [show m + 1 - k = r + 2 by omega] at h1
  rw [show m - k = r + 1 by omega] at h2
  have h3 : (m + 1).choose k * ((r + 2) * (k + 1)) = m.choose (k + 1) * ((r + 2) * (k + 1)) := by
    calc (m + 1).choose k * ((r + 2) * (k + 1))
        = ((m + 1).choose k * (r + 2)) * (k + 1) := by ring
      _ = m.choose k * ((m + 1) * (k + 1)) := by rw [← h1]; ring
      _ = (m.choose k * (r + 1)) * (r + 2) := by rw [h]; ring
      _ = m.choose (k + 1) * ((r + 2) * (k + 1)) := by rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h3

/-- Solutions of the norm equation give collisions of multiplicity at least three. -/
theorem three_le_multiplicity_of_norm {u v : ℕ} (hu : 1 ≤ u)
    (h : v ^ 2 = u * v + u ^ 2 + 1) :
    3 ≤ multiplicity (((u + v) * (u + 2 * v)).choose (u * (u + 2 * v))) := by
  have huv : u < v := by nlinarith
  obtain ⟨d, rfl⟩ : ∃ d, v = u + 1 + d := ⟨v - u - 1, by omega⟩
  set v := u + 1 + d with hv
  set w := u + 2 * v with hw
  have hw5 : 5 ≤ w := by omega
  have hk : w ≤ u * w := Nat.le_mul_of_pos_left w hu
  have hvw : u * w + w + d * w = v * w := by rw [hv]; ring
  have hdw : 0 ≤ d * w := Nat.zero_le _
  have hn : (u + v) * w = u * w + v * w := by ring
  obtain ⟨r, hr⟩ : ∃ r, v * w = r + 2 := ⟨v * w - 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, (u + v) * w = m + 1 := ⟨(u + v) * w - 1, by omega⟩
  have hkey : (m + 1) * (u * w + 1) = (r + 2) * (r + 1) := by
    have e : (u + v) * w * (u * w + 1) + v * w = (v * w) * (v * w) := by
      have : (v * w) * (v * w) = v ^ 2 * w ^ 2 := by ring
      rw [this, h, hw]; ring
    rw [hm, hr] at e
    nlinarith
  have hcol := collision_of_eq (m := m) (k := u * w) (r := r) (by omega) hkey
  rw [hm]
  have r1 : Rep ((m + 1).choose (u * w)) (m + 1) (u * w) := ⟨by omega, by omega, rfl⟩
  have r2 : Rep ((m + 1).choose (u * w)) m (u * w + 1) := ⟨by omega, by omega, hcol.symm⟩
  have hlt := r1.row_lt (by omega)
  have hsub : (↑({(m + 1).choose (u * w), m + 1, m} : Finset ℕ) : Set ℕ) ⊆
      repSet ((m + 1).choose (u * w)) := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, rep_self (by omega)⟩
    · exact ⟨_, r1⟩
    · exact ⟨_, r2⟩
  have hcard := Set.ncard_le_ncard hsub (repSet_finite _)
  rw [Set.ncard_coe_finset, Finset.card_eq_three.2
    ⟨_, _, _, by omega, by omega, by omega, rfl⟩] at hcard
  exact hcard

/-- The norm equation has solutions with `u` arbitrarily large. -/
theorem exists_norm_solution (N : ℕ) : ∃ u v : ℕ, N < u ∧ v ^ 2 = u * v + u ^ 2 + 1 := by
  induction N with
  | zero => exact ⟨1, 2, by omega, by norm_num⟩
  | succ N ih =>
    obtain ⟨u, v, hu, h⟩ := ih
    have hv : 0 < v := by nlinarith
    exact ⟨u + v, u + 2 * v, by omega, by nlinarith⟩

/-- Infinitely many values have multiplicity at least three. -/
theorem infinite_three_le_multiplicity : {a : ℕ | 3 ≤ multiplicity a}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨u, v, hu, h⟩ := exists_norm_solution N
  refine ⟨_, three_le_multiplicity_of_norm (by omega) h, ?_⟩
  have huv : u < v := by nlinarith
  have hr : Rep (((u + v) * (u + 2 * v)).choose (u * (u + 2 * v)))
      ((u + v) * (u + 2 * v)) (u * (u + 2 * v)) :=
    ⟨by nlinarith, by nlinarith, rfl⟩
  have := hr.row_le
  nlinarith

end Erdos849
