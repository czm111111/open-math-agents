import OMAStatements.S_oeis_a163250

open OMA.S_oeis_a163250

private theorem bound : ∀ n : ℕ, n^2 + 4*n + 8 ≤ Nat.fib (n+6) :=
  Nat.twoStepInduction (by decide) (by decide) fun n h₀ h₁ => by
    rw [Nat.fib_add_two]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  rintro (_|_|_|n) hn <;> simp [a] at *
  have := bound (n+1)
  have := bound (n+2)
  rw [Nat.fib_add_two]
  ring_nf at *
  omega
