import Erdos849.SliceBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Exact multiplicities 1, 2, 3, 4

Each value is classified by a central cutoff and one certificate (hit or bracket) per column.
-/

namespace Erdos849

open Nat

theorem rep_two_iff (n k : ℕ) : Rep 2 n k ↔ (n = 2 ∧ k = 1) := by
  constructor
  · intro h
    have hk := h.1
    have hK := h.column_lt (K := 2) (by decide)
    obtain rfl : k = 1 := by omega
    exact ⟨h.eq_of_hit (by decide) (by decide), rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact rep_self (by omega)

theorem rep_six_iff (n k : ℕ) : Rep 6 n k ↔ (n = 6 ∧ k = 1) ∨ (n = 4 ∧ k = 2) := by
  constructor
  · intro h
    have hk := h.1
    have hK := h.column_lt (K := 3) (by decide)
    interval_cases k
    · exact Or.inl ⟨h.eq_of_hit (by decide) (by decide), rfl⟩
    · exact Or.inr ⟨h.eq_of_hit (by decide) (by decide), rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact rep_self (by omega)
    · exact ⟨by decide, by decide, by decide⟩

theorem choose_16_2 : choose 16 2 = 120 := by rw [Nat.choose_two_right]
theorem choose_10_3 : choose 10 3 = 120 := rfl
theorem choose_78_2 : choose 78 2 = 3003 := by rw [Nat.choose_two_right]
theorem choose_15_5 : choose 15 5 = 3003 := rfl
theorem choose_14_6 : choose 14 6 = 3003 := rfl
theorem choose_8_4 : choose 8 4 = 70 := rfl
theorem choose_9_4 : choose 9 4 = 126 := rfl
theorem choose_10_5 : choose 10 5 = 252 := rfl
theorem choose_27_3 : choose 27 3 = 2925 := rfl
theorem choose_28_3 : choose 28 3 = 3276 := rfl
theorem choose_17_4 : choose 17 4 = 2380 := rfl
theorem choose_18_4 : choose 18 4 = 3060 := rfl
theorem choose_14_7 : choose 14 7 = 3432 := rfl

theorem rep_120_iff (n k : ℕ) :
    Rep 120 n k ↔ (n = 120 ∧ k = 1) ∨ (n = 16 ∧ k = 2) ∨ (n = 10 ∧ k = 3) := by
  constructor
  · intro h
    have hk := h.1
    have hK := h.column_lt (K := 5) (by rw [show 2 * 5 = 10 from rfl, choose_10_5]; omega)
    interval_cases k
    · exact Or.inl ⟨h.eq_of_hit (by omega) (Nat.choose_one_right _), rfl⟩
    · exact Or.inr (Or.inl ⟨h.eq_of_hit (by omega) choose_16_2, rfl⟩)
    · exact Or.inr (Or.inr ⟨h.eq_of_hit (by omega) choose_10_3, rfl⟩)
    · exact absurd h (not_rep_of_bracket (m := 8) (by rw [choose_8_4]; omega)
        (by rw [choose_9_4]; omega) n)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact rep_self (by omega)
    · exact ⟨by omega, by omega, choose_16_2⟩
    · exact ⟨by omega, by omega, choose_10_3⟩

theorem rep_3003_iff (n k : ℕ) :
    Rep 3003 n k ↔
      (n = 3003 ∧ k = 1) ∨ (n = 78 ∧ k = 2) ∨ (n = 15 ∧ k = 5) ∨ (n = 14 ∧ k = 6) := by
  constructor
  · intro h
    have hk := h.1
    have hK := h.column_lt (K := 7) (by rw [show 2 * 7 = 14 from rfl, choose_14_7]; omega)
    interval_cases k
    · exact Or.inl ⟨h.eq_of_hit (by omega) (Nat.choose_one_right _), rfl⟩
    · exact Or.inr (Or.inl ⟨h.eq_of_hit (by omega) choose_78_2, rfl⟩)
    · exact absurd h (not_rep_of_bracket (m := 27) (by rw [choose_27_3]; omega)
        (by rw [choose_28_3]; omega) n)
    · exact absurd h (not_rep_of_bracket (m := 17) (by rw [choose_17_4]; omega)
        (by rw [choose_18_4]; omega) n)
    · exact Or.inr (Or.inr (Or.inl ⟨h.eq_of_hit (by omega) choose_15_5, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.eq_of_hit (by omega) choose_14_6, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact rep_self (by omega)
    · exact ⟨by omega, by omega, choose_78_2⟩
    · exact ⟨by omega, by omega, choose_15_5⟩
    · exact ⟨by omega, by omega, choose_14_6⟩

theorem repSet_two : repSet 2 = ↑({2} : Finset ℕ) := by
  ext n; simp [mem_repSet, rep_two_iff]

theorem repSet_six : repSet 6 = ↑({6, 4} : Finset ℕ) := by
  ext n; simp [mem_repSet, rep_six_iff, exists_or]

theorem repSet_120 : repSet 120 = ↑({120, 16, 10} : Finset ℕ) := by
  ext n; simp [mem_repSet, rep_120_iff, exists_or]

theorem repSet_3003 : repSet 3003 = ↑({3003, 78, 15, 14} : Finset ℕ) := by
  ext n; simp [mem_repSet, rep_3003_iff, exists_or]

theorem multiplicity_two : multiplicity 2 = 1 := by
  rw [multiplicity, repSet_two, Set.ncard_coe_finset]; rfl

theorem multiplicity_six : multiplicity 6 = 2 := by
  rw [multiplicity, repSet_six, Set.ncard_coe_finset]; rfl

theorem multiplicity_120 : multiplicity 120 = 3 := by
  rw [multiplicity, repSet_120, Set.ncard_coe_finset]; rfl

theorem multiplicity_3003 : multiplicity 3003 = 4 := by
  rw [multiplicity, repSet_3003, Set.ncard_coe_finset]; rfl

/-- The source statement of Erdős Problem 849 restricted to `t ≤ 4`, with the set written out
exactly as in FormalConjectures. The unrestricted statement is open. -/
theorem erdos_849_of_le_four :
    ∀ t ≥ 1, t ≤ 4 → ∃ a : ℕ,
      {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}.ncard = t := by
  intro t h1 h4
  interval_cases t
  · exact ⟨2, multiplicity_two⟩
  · exact ⟨6, multiplicity_six⟩
  · exact ⟨120, multiplicity_120⟩
  · exact ⟨3003, multiplicity_3003⟩

end Erdos849
