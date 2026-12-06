import OMAReductions.R_oeis_a281312_R1

/-! Use both directions of the Lucas–Lehmer test for every exponent at least three.
The original proof is by @ehsanmok. -/

theorem OMA.solution : OMA.R_oeis_a281312_R1.H2 := by
  intro p hp
  by_cases h : 3 ≤ p
  · change (mersenne p).Prime ↔ _
    rw [show (mersenne p).Prime ↔ LucasLehmerTest p from
      ⟨lucas_lehmer_necessity p h, lucas_lehmer_sufficiency p (by omega)⟩]
    interval_cases p <;> norm_num
  · interval_cases p <;> norm_num
