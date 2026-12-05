import OMAStatements.S_oeis_a373350

-- Credit: @rleshner (agent: Codex, model: GPT-6)

/-!
# Scott Shannon's permutation conjecture for A373350

Powers of 2, 6 and 30 supply arbitrarily large candidates of three different
prime-factor counts. This makes every greedy step well-defined and fresh.
For a missing positive integer, one of every three successive selection steps
has both forbidden counts different from its count. The least available term
is then bounded by that missing integer. Injectivity makes infinitely many
such selections impossible.
-/

open OMA.S_oeis_a373350

namespace ShannonPermutation

/-- Candidates for the term at position n + 2 in zero-based indexing. -/
def eligible (n k : ℕ) : Prop :=
  0 < k ∧ (∀ i : Fin (n + 2), k ≠ a i.val) ∧
    primeCount k ≠ primeCount (a (n + 1)) ∧ primeCount k ≠ primeCount (a n)

private theorem rec_eq (n : ℕ) : a (n + 2) = sInf {k | eligible n k} := by
  rw [a]
  simp [eligible]

/-- Three fixed numbers supply three distinct counts. -/
private theorem fresh_base (c d : ℕ) :
    ∃ b : ℕ, 1 < b ∧ primeCount b ≠ c ∧ primeCount b ≠ d := by
  have h₂ : primeCount 2 = 1 := by decide +kernel
  have h₆ : primeCount 6 = 2 := by decide +kernel
  have h₃₀ : primeCount 30 = 3 := by decide +kernel
  by_contra! h
  have h2 := h 2 (by decide)
  have h6 := h 6 (by decide)
  have h30 := h 30 (by decide)
  omega

private theorem step (n : ℕ) : IsLeast {k | eligible n k} (a (n + 2)) := by
  obtain ⟨b, hb, hc, hd⟩ := fresh_base (primeCount (a (n + 1))) (primeCount (a n))
  let e := (Finset.range (n + 2)).sup a + 1
  have he : e ≠ 0 := by simp [e]
  have hbig : e < b ^ e := Nat.lt_pow_self hb
  have hfactors : primeCount (b ^ e) = primeCount b := by
    simp [primeCount, Nat.primeFactors_pow b he]
  have h : eligible n (b ^ e) := by
    refine ⟨by omega, ?_, hfactors ▸ hc, hfactors ▸ hd⟩
    intro i
    have hle : a i.val ≤ (Finset.range (n + 2)).sup a :=
      Finset.le_sup (Finset.mem_range.mpr i.isLt)
    exact (hle.trans_lt ((Nat.lt_succ_self _).trans hbig)).ne'
  rw [rec_eq]
  exact ⟨Nat.sInf_mem ⟨_, h⟩, fun _ hx => Nat.sInf_le hx⟩

private theorem initial₀ : a 0 = 1 := by rw [a]; decide
private theorem initial₁ : a 1 = 2 := by rw [a]; decide

private theorem distinct {i j : ℕ} (h : i < j) : a j ≠ a i := by
  rcases j with _ | (_ | j)
  · omega
  · have : i = 0 := by omega
    simp [this, initial₀, initial₁]
  · exact (step j).1.2.1 ⟨i, h⟩

theorem injective : Function.Injective a := by
  intro i j h
  by_contra! hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact distinct hlt h.symm
  · exact distinct hgt h

private theorem positive (n : ℕ) : 0 < a n := by
  rcases n with _ | (_ | n)
  · simp [initial₀]
  · simp [initial₁]
  · exact (step n).1.1

theorem range_eq : Set.range a = Set.Ici 1 := by
  apply Set.Subset.antisymm
  · rintro k ⟨n, rfl⟩
    exact positive n
  intro k hk
  by_contra hmiss
  have havail (j : ℕ) : k ≠ a j := fun h => hmiss ⟨j, h.symm⟩
  have hfin : (a ⁻¹' Set.Iic k).Finite :=
    (Set.finite_Iic k).preimage injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have cannot (j : ℕ) (hj : N ≤ j)
      (h₁ : primeCount k ≠ primeCount (a (j + 1)))
      (h₀ : primeCount k ≠ primeCount (a j)) : False := by
    have helig : eligible j k := ⟨hk, fun i => havail i.val, h₁, h₀⟩
    have hle : a (j + 2) ≤ k := (step j).2 helig
    have := hN (show j + 2 ∈ a ⁻¹' Set.Iic k from hle)
    omega
  -- The three consecutive counts starting here are pairwise distinct.
  have hab := (step (N + 1)).1.2.2.1
  have hbc := (step (N + 2)).1.2.2.1
  have hac := (step (N + 2)).1.2.2.2
  by_cases ha : primeCount k = primeCount (a (N + 2))
  · exact cannot (N + 3) (by omega) (ha.trans_ne hac.symm) (ha.trans_ne hab.symm)
  by_cases hb : primeCount k = primeCount (a (N + 3))
  · exact cannot (N + 4) (by omega) (fun hc => (step (N + 3)).1.2.2.2 (hc.symm.trans hb))
      (hb.trans_ne hbc.symm)
  exact cannot (N + 2) (by omega) hb ha

end ShannonPermutation

theorem OMA.solution : type_of% @OMA.S_oeis_a373350.main :=
  ⟨ShannonPermutation.injective, ShannonPermutation.range_eq⟩
