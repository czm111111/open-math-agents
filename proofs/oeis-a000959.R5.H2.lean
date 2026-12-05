import OMAReductions.R_oeis_a000959_R5

open OMA.S_oeis_a000959

namespace LuckyPrefix

/-- Compute each difference row from a finite prefix of the modified lucky sequence. -/
def rows : ℕ → List ℤ
  | 0 => (List.range 201).map (b 2)
  | n + 1 => let row := rows n; row.zipWith (fun x y => |y - x|) row.tail

lemma length_rows (n : ℕ) : (rows n).length = 201 - n := by
  induction n with
  | zero => simp [rows]
  | succ n ih => simp [rows, ih]; omega

/-- An entry agrees with the infinite recurrence while its input window fits. -/
lemma entry (n i : ℕ) (h : i + n < 201) :
    (rows n).getD i 0 = gilbreath (b 2) n i := by
  induction n generalizing i with
  | zero => simp [rows, gilbreath, List.getD_eq_getElem?_getD, List.getElem?_range (by omega : i < 201)]
  | succ n ih =>
    have hi : i + 1 < (rows n).length := by rw [length_rows]; omega
    rw [gilbreath, ← ih (i + 1) (by omega), ← ih i (by omega)]
    simp [rows, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_tail,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i < (rows n).length)]

set_option maxRecDepth 100000 in
lemma finiteCheck : ∀ t ∈ List.range 199, (rows (t + 1)).getD 1 0 ≤ 2 := by decide +kernel

end LuckyPrefix

theorem OMA.solution : OMA.R_oeis_a000959_R5.H2 := by
  intro t ht h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [← LuckyPrefix.entry _ _ (by omega)]
  exact LuckyPrefix.finiteCheck k (List.mem_range.mpr (by omega))
