import Mathlib

/-!
# Corrected recurrences for four elementary cellular automata sequences

The original recurrence ranges for OEIS A267589, A267876, A267877 and A267882
include an exception at index five. This file derives the corrected recurrences
from the single-cell initial state and verifies the generating functions.

The OEIS entries credit the proposed recurrences and ordinary generating
functions to Colin Barker, and the exponential generating function for A267882
to Stefano Spezia. Earlier Left to Solve refutations are #30464, #23080, #23078,
and #30469. The classification of finite exceptional indices is also reported
in the periodic-row certificate study at https://www.openwitness.net/p/10906.
-/

namespace CorrectedCellularAutomata

open Finset PowerSeries

/-- Wolfram's rule numbering, with the left neighbour in the highest bit. -/
def rule (code : ℕ) (left center right : Bool) : Bool :=
  code.testBit (4 * left.toNat + 2 * center.toNat + right.toNat)

/-- The infinite row at time `t`, with a single initially active cell. -/
def row (code : ℕ) : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => rule code (row code t (i - 1)) (row code t i) (row code t (i + 1))

private theorem outside (code : ℕ) (zeroRule : rule code false false false = true)
    (oneRule : rule code true true true = true) (t : ℕ) (i : ℤ)
    (ht : 1 ≤ t) (hi : i < -(t : ℤ) ∨ (t : ℤ) < i) : row code t i = true := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
      rw [row]
      cases t with
      | zero =>
          simp only [row]
          rw [decide_eq_false (by omega : i - 1 ≠ 0), decide_eq_false (by omega : i ≠ 0),
            decide_eq_false (by omega : i + 1 ≠ 0), zeroRule]
      | succ t =>
          rw [ih (i - 1) (by omega) (by omega), ih i (by omega) (by omega),
            ih (i + 1) (by omega) (by omega), oneRule]

/-- The Rule 169 right half-line is permanently active from time five. -/
theorem rule169_right_active (t : ℕ) (i : ℤ) (ht : 5 ≤ t) (hi : 0 ≤ i) :
    row 169 t i = true := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
      by_cases base : t = 4
      · subst t
        by_cases bound : i ≤ 5
        · interval_cases i <;> decide
        · exact outside 169 (by decide) (by decide) 5 i (by decide) (Or.inr (by omega))
      · rw [row, ih i (by omega) hi, ih (i + 1) (by omega) (by omega)]
        cases row 169 t (i - 1) <;> decide

/-- At time four Rule 233 reaches the all-active fixed point. -/
theorem rule233_active (t : ℕ) (i : ℤ) (ht : 4 ≤ t) : row 233 t i = true := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
      by_cases base : t = 3
      · subst t
        by_cases low : -4 ≤ i
        · by_cases high : i ≤ 4
          · interval_cases i <;> decide
          · exact outside 233 (by decide) (by decide) 4 i (by decide) (Or.inr (by omega))
        · exact outside 233 (by decide) (by decide) 4 i (by decide) (Or.inl (by omega))
      · rw [row, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
        decide

/-- A267589: the Rule 169 central column, read in base two. -/
def central169 (n : ℕ) : ℕ :=
  ∑ t ∈ range (n + 1), if row 169 t 0 then 2 ^ (n - t) else 0

/-- Rule 233's visible row read in base ten (A267876) or base two (A267877). -/
def numeral233 (base n : ℕ) : ℕ :=
  ∑ k ∈ range (2 * n + 1),
    if row 233 n ((k : ℤ) - n) then base ^ (2 * n - k) else 0

/-- Number of active cells in the visible Rule 233 row. -/
def active233 (n : ℕ) : ℕ :=
  ∑ k ∈ range (2 * n + 1), if row 233 n ((n : ℤ) - k) then 1 else 0

/-- A267882: the cumulative number of visible active cells. -/
def total233 (n : ℕ) : ℕ := ∑ t ∈ range (n + 1), active233 t

private theorem central_step (n : ℕ) (h : 4 ≤ n) :
    central169 (n + 1) = 2 * central169 n + 1 := by
  unfold central169
  rw [sum_range_succ, rule169_right_active (n + 1) 0 (by omega) (by omega), if_pos rfl,
    Nat.sub_self, pow_zero, mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have ht' : t ≤ n := by simpa using Nat.le_of_lt_succ (mem_range.mp ht)
  rw [show n + 1 - t = n - t + 1 by omega, pow_succ']
  split <;> simp

private theorem numeral_sum (base n : ℕ) (hn : 4 ≤ n) :
    numeral233 base n = ∑ i ∈ range (2 * n + 1), base ^ i := by
  unfold numeral233
  simp only [rule233_active n _ hn, if_true]
  simpa using sum_range_reflect (fun i : ℕ => base ^ i) (2 * n + 1)

private theorem geom_step (base length : ℕ) :
    (∑ i ∈ range (length + 2), base ^ i) =
      base ^ 2 * (∑ i ∈ range length, base ^ i) + base + 1 := by
  rw [sum_range_succ', sum_range_succ', pow_zero, pow_one, mul_sum]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [show i + 1 + 1 = 2 + i by omega, pow_add]

private theorem numeral_step (base n : ℕ) (hn : 4 ≤ n) :
    numeral233 base (n + 1) = base ^ 2 * numeral233 base n + base + 1 := by
  rw [numeral_sum _ _ (by omega), numeral_sum _ _ hn,
    show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, geom_step]

private theorem total_formula (n : ℕ) (hn : 3 ≤ n) :
    (total233 n : ℤ) = ((n : ℤ) + 1) ^ 2 - 6 := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases base : n = 2
      · subst n
        decide
      · have rowCount : active233 (n + 1) = 2 * (n + 1) + 1 := by
          unfold active233
          simp [rule233_active (n + 1) _ (by omega : 4 ≤ n + 1)]
        unfold total233 at *
        rw [sum_range_succ, rowCount, Nat.cast_add, ih (by omega)]
        push_cast
        ring

/-- The recurrence for A267589 holds from index six onward. -/
theorem recurrence267589 (n : ℕ) (hn : 6 ≤ n) :
    (central169 n : ℤ) = 3 * central169 (n - 1) - 2 * central169 (n - 2) := by
  have a := central_step (n - 1) (by omega)
  have b := central_step (n - 2) (by omega)
  rw [show n - 1 + 1 = n by omega] at a
  rw [show n - 2 + 1 = n - 1 by omega] at b
  exact_mod_cast (show (central169 n : ℤ) =
      3 * (central169 (n - 1) : ℤ) - 2 * (central169 (n - 2) : ℤ) by omega)

private theorem numeral_recurrence (base n : ℕ) (hn : 6 ≤ n) :
    (numeral233 base n : ℤ) = ((base : ℤ) ^ 2 + 1) * numeral233 base (n - 1) -
      (base : ℤ) ^ 2 * numeral233 base (n - 2) := by
  have a := numeral_step base (n - 1) (by omega)
  have b := numeral_step base (n - 2) (by omega)
  rw [show n - 1 + 1 = n by omega] at a
  rw [show n - 2 + 1 = n - 1 by omega] at b
  have ai : (numeral233 base n : ℤ) =
      (base : ℤ) ^ 2 * numeral233 base (n - 1) + base + 1 := by exact_mod_cast a
  have bi : (numeral233 base (n - 1) : ℤ) =
      (base : ℤ) ^ 2 * numeral233 base (n - 2) + base + 1 := by exact_mod_cast b
  rw [ai]
  linear_combination -bi

/-- A267876 reads the binary digits as a decimal numeral. -/
theorem recurrence267876 (n : ℕ) (hn : 6 ≤ n) :
    (numeral233 10 n : ℤ) =
      101 * numeral233 10 (n - 1) - 100 * numeral233 10 (n - 2) := by
  exact numeral_recurrence 10 n hn

/-- A267877 reads the same binary digits in base two. -/
theorem recurrence267877 (n : ℕ) (hn : 6 ≤ n) :
    (numeral233 2 n : ℤ) =
      5 * numeral233 2 (n - 1) - 4 * numeral233 2 (n - 2) := by
  exact numeral_recurrence 2 n hn

/-- The recurrence for the cumulative count A267882 holds from index six. -/
theorem recurrence267882 (n : ℕ) (hn : 6 ≤ n) :
    (total233 n : ℤ) = 3 * total233 (n - 1) - 3 * total233 (n - 2) + total233 (n - 3) := by
  rw [total_formula n (by omega), total_formula (n - 1) (by omega),
    total_formula (n - 2) (by omega), total_formula (n - 3) (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)]
  ring

/-- Each source recurrence fails at the same index. -/
theorem exceptions_at_five :
    (central169 5 : ℤ) ≠ 3 * central169 4 - 2 * central169 3 ∧
    (numeral233 10 5 : ℤ) ≠ 101 * numeral233 10 4 - 100 * numeral233 10 3 ∧
    (numeral233 2 5 : ℤ) ≠ 5 * numeral233 2 4 - 4 * numeral233 2 3 ∧
    (total233 5 : ℤ) ≠ 3 * total233 4 - 3 * total233 3 + total233 2 := by
  decide


private theorem coeff_term {R : Type*} [CommRing R] (series : PowerSeries R)
    (scalar : R) (k n : ℕ) :
    coeff n (series * (C scalar * X ^ k)) =
      scalar * (if k ≤ n then coeff (n - k) series else 0) := by
  rw [show series * (C scalar * X ^ k) = C scalar * (series * X ^ k) by ring,
    coeff_C_mul, coeff_mul_X_pow']

private theorem coeff_linear {R : Type*} [CommRing R] (series : PowerSeries R)
    (scalar : R) (n : ℕ) : coeff n (series * (C scalar * X)) =
      scalar * (if 1 ≤ n then coeff (n - 1) series else 0) := by
  simpa using coeff_term series scalar 1 n

/-- Barker's ordinary generating function for A267589 is valid as published. -/
theorem ogf267589 :
    mk (fun n => (central169 n : ℤ)) * ((1 - X) * (1 - 2 * X)) =
      1 - X + X ^ 2 - X ^ 3 + X ^ 5 := by
  rw [show (1 - X) * (1 - 2 * X) = (1 - C (3 : ℤ) * X + C 2 * X ^ 2) by
    norm_num [map_ofNat]; ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_linear, coeff_term,
    coeff_mk, coeff_one, coeff_X, coeff_X_pow]
  by_cases hn : n < 6
  · interval_cases n <;> decide
  · simp only [if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
      if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2),
      if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 5)]
    linarith [recurrence267589 n (by omega)]

/-- Barker's ordinary generating function for A267876 is valid as published. -/
theorem ogf267876 :
    mk (fun n => (numeral233 10 n : ℤ)) * ((1 - X) * (1 - 100 * X)) =
      1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 := by
  rw [show (1 - X) * (1 - 100 * X) = (1 - C (101 : ℤ) * X + C 100 * X ^ 2) by
    norm_num [map_ofNat]; ring]
  rw [show (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 :
      PowerSeries ℤ) = 1 - C 101 * X ^ 1 + C 10201 * X ^ 2 + C 89910 * X ^ 3 -
        C 100000 * X ^ 5 by norm_num [map_ofNat]]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_linear, coeff_term,
    coeff_mk, coeff_one, coeff_C_mul_X_pow]
  by_cases hn : n < 6
  · interval_cases n <;> decide
  · simp only [if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
      if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2),
      if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 5)]
    linarith [recurrence267876 n (by omega)]

/-- Barker's ordinary generating function for A267877 is valid as published. -/
theorem ogf267877 :
    mk (fun n => (numeral233 2 n : ℤ)) * ((1 - X) * (1 - 4 * X)) =
      1 - 5 * X + 25 * X ^ 2 + 14 * X ^ 3 - 32 * X ^ 5 := by
  rw [show (1 - X) * (1 - 4 * X) = (1 - C (5 : ℤ) * X + C 4 * X ^ 2) by
    norm_num [map_ofNat]; ring]
  rw [show (1 - 5 * X + 25 * X ^ 2 + 14 * X ^ 3 - 32 * X ^ 5 :
      PowerSeries ℤ) = 1 - C 5 * X ^ 1 + C 25 * X ^ 2 + C 14 * X ^ 3 - C 32 * X ^ 5 by
    norm_num [map_ofNat]]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_linear, coeff_term,
    coeff_mk, coeff_one, coeff_C_mul_X_pow]
  by_cases hn : n < 6
  · interval_cases n <;> decide
  · simp only [if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
      if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2),
      if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 5)]
    linarith [recurrence267877 n (by omega)]

/-- Barker's ordinary generating function for A267882 is valid as published. -/
theorem ogf267882 :
    mk (fun n => (total233 n : ℤ)) * (1 - X) ^ 3 =
      1 - 2 * X + 4 * X ^ 2 - X ^ 5 := by
  rw [show (1 - X) ^ 3 = (1 - C (3 : ℤ) * X + C 3 * X ^ 2 - X ^ 3) by
    norm_num [map_ofNat]; ring]
  rw [show (1 - 2 * X + 4 * X ^ 2 - X ^ 5 : PowerSeries ℤ) =
      1 - C 2 * X ^ 1 + C 4 * X ^ 2 - X ^ 5 by norm_num [map_ofNat]]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_linear, coeff_term,
    coeff_mul_X_pow', coeff_mk, coeff_one, coeff_C, coeff_X_pow]
  by_cases hn : n < 6
  · interval_cases n <;> decide
  · simp only [if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
      if_pos (by omega : 3 ≤ n), if_neg (by omega : n ≠ 0), if_neg (by omega : n - 1 ≠ 0),
      if_neg (by omega : n - 2 ≠ 0), if_neg (by omega : n ≠ 5)]
    linarith [recurrence267882 n (by omega)]

/-- Spezia's exponential generating function for A267882 is valid as published. -/
theorem egf267882 :
    mk (fun n => (total233 n : ℚ) / (Nat.factorial n : ℚ)) =
      PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 := by
  rw [show (X ^ 2 + 3 * X - 5 : PowerSeries ℚ) =
      X ^ 2 + C 3 * X - C 5 by norm_num [map_ofNat]]
  rw [show (3 * X : PowerSeries ℚ) = C 3 * X ^ 1 by norm_num [map_ofNat]]
  rw [show (6 : PowerSeries ℚ) = C 6 by norm_num [map_ofNat]]
  ext n
  simp only [mul_add, mul_sub, map_add, map_sub, coeff_mul_X_pow', coeff_linear,
    coeff_mk, mul_comm (exp ℚ) (C 5), coeff_C_mul, coeff_C, coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply]
  by_cases hn : n < 3
  · have initial₀ : total233 0 = 1 := by decide
    have initial₁ : total233 1 = 1 := by decide
    have initial₂ : total233 2 = 4 := by decide
    interval_cases n <;> norm_num [initial₀, initial₁, initial₂, Nat.factorial]
  · have h : 3 ≤ n := by omega
    have f : (total233 n : ℚ) = ((n : ℚ) + 1) ^ 2 - 6 := by
      exact_mod_cast total_formula n h
    have f₁ : (n.factorial : ℚ) = n * ((n - 1).factorial : ℚ) := by
      have eqn := Nat.factorial_succ (n - 1)
      rw [show n - 1 + 1 = n by omega] at eqn
      exact_mod_cast eqn
    have f₂ : ((n - 1).factorial : ℚ) =
        ((n : ℚ) - 1) * ((n - 2).factorial : ℚ) := by
      have eqn := Nat.factorial_succ (n - 2)
      rw [show n - 2 + 1 = n - 1 by omega] at eqn
      exact_mod_cast (show ((n - 1).factorial : ℚ) =
          ((n : ℚ) - 1) * ((n - 2).factorial : ℚ) by
        rw [eqn, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
        norm_num)
    simp only [if_pos (by omega : 2 ≤ n), if_pos (by omega : 1 ≤ n),
      if_neg (by omega : n ≠ 0), if_neg (by omega : n - 1 ≠ 0),
      if_neg (by omega : n - 2 ≠ 0), add_zero]
    rw [f, f₁, f₂]
    have positiveN : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    have positiveDiff : (0 : ℚ) < (n : ℚ) - 1 := by
      have : (1 : ℚ) < n := by exact_mod_cast (show 1 < n by omega)
      linarith
    have positiveFac : (0 : ℚ) < ((n - 2).factorial : ℚ) := by positivity
    field_simp
    ring

end CorrectedCellularAutomata
