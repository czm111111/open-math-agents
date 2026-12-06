import OMAStatements.S_oeis_a195673

open OMA.S_oeis_a195673 Polynomial Finset

private theorem outside (p q : ℤ) : ∀ n k : ℕ, n < k → T p q n k = 0
  | 0, k, h => by simp [T, show k ≠ 0 by omega]
  | 1, k, h => by simp [T, show k ≠ 0 by omega]
  | n+2, k, h => by
    simp [T, show 2 ≤ k by omega, outside p q (n+1) k (by omega),
      outside p q n (k-2) (by omega)]

private theorem recurrence (p q : ℤ) (n : ℕ) :
    poly p q (n+2) = X * poly p q (n+1) - poly p q n := by
  have preceding : ∑ k ∈ range (n+3), C (T p q (n+1) k) * X^(n+2-k) =
      X * poly p q (n+1) := by
    rw [sum_range_succ, outside p q (n+1) (n+2) (by omega)]
    simp only [map_zero, zero_mul, add_zero, poly, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    rw [show n+2-k = n+1-k+1 by omega, pow_succ]
    ring
  have earlier : ∑ k ∈ range (n+3), C (if 2 ≤ k then T p q n (k-2) else 0) *
      X^(n+2-k) = poly p q n := by
    rw [sum_range_succ', sum_range_succ']
    simp [poly]
  rw [← preceding, ← earlier, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [T, C_sub, sub_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a195673.main := by
  intro p q n
  induction n using Nat.twoStepInduction with
  | zero => simp [poly, T]
  | one => simp [poly, T]; ring
  | more n h₀ h₁ =>
    rw [recurrence, recurrence]
    push_cast at *
    rw [Chebyshev.S_add_two, ← h₀, ← h₁]
    ring
