import OMAStatements.S_mo_103165
import Mathlib

/-!
Credit: @ECqwq. The weighted inclusion-exclusion theorem is from Mathlib.
-/

open OMA.S_mo_103165

theorem OMA.solution : type_of% @OMA.S_mo_103165.main := by
  classical
  intro region A inst w
  have covered : tatami region = (squares region).inf (fun p => (missing region p)ᶜ) := by
    rw [← Finset.compl_sup]
    ext m
    simp only [tatami, missing, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, Finset.mem_sup, not_exists, not_and]
  rw [covered]
  exact Finset.inclusion_exclusion_sum_inf_compl (squares region)
    (missing region) (weight w)
