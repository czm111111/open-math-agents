import OMAStatements.S_oeis_a205526

-- Credit: @czm111111
-- The prime direction follows from Euler's criterion in each quadratic quotient.
-- For the converse, split squarefree moduli from moduli with a repeated prime factor.

namespace OMA.R_oeis_a205526_R1

open Polynomial
open OMA.S_oeis_a205526

private theorem exists_nonsquare_trace (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ t : ZMod p, ¬ IsSquare (t ^ 2 - 4) := by
  classical
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
  by_contra! h
  let f : (ZMod p)ˣ → ZMod p := fun u => (u : ZMod p) + (↑u⁻¹ : ZMod p)
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨s, hs⟩ := h t
    let a : ZMod p := (t + s) / 2
    let b : ZMod p := (t - s) / 2
    have hab : a * b = 1 := by
      dsimp [a, b]
      field_simp
      linear_combination hs
    have hsum : a + b = t := by
      dsimp [a, b]
      field_simp
      ring
    exact ⟨⟨a, b, hab, by rwa [mul_comm]⟩, hsum⟩
  have hc := Fintype.card_le_of_surjective f hs
  rw [ZMod.card, ZMod.card_units] at hc
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  omega

private theorem norm_of_trace (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] [CharP R p] (hp : p ≠ 2)
    (c : ZMod p) (hdisc : (c ^ 2 - 4) ^ (p / 2) = -1)
    (r : R) (hroot : r ^ 2 - algebraMap (ZMod p) R c * r + 1 = 0) :
    (r + 2) ^ (p + 1) = 5 + 2 * algebraMap (ZMod p) R c := by
  let φ := algebraMap (ZMod p) R
  have htwo : IsUnit (2 : R) := by
    rw [← map_ofNat φ]
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hpodd : Odd p := (Nat.Prime.odd_of_ne_two Fact.out hp)
  have e : 2 * (p / 2) + 1 = p := by
    have hm := Nat.odd_iff.mp hpodd
    omega
  have hc (t : ZMod p) : (φ t) ^ p = φ t := by
    rw [← map_pow, ZMod.pow_card]
  have hv : (2 * r - φ c)^2 = φ (c^2 - 4) := by
    rw [map_sub, map_pow, map_ofNat]
    linear_combination 4 * hroot
  have hf : (2 * r - φ c) ^ p = -(2 * r - φ c) := calc
    _ = (2 * r - φ c) ^ (2 * (p / 2) + 1) := by rw [e]
    _ = ((2 * r - φ c) ^ 2) ^ (p / 2) * (2 * r - φ c) := by
      rw [pow_succ, pow_mul]
    _ = _ := by rw [hv, ← map_pow, hdisc, map_neg, map_one, neg_one_mul]
  have htwoPow : (2 : R) ^ p = 2 := by
    simpa only [map_ofNat] using hc (2 : ZMod p)
  have hr : r ^ p = φ c - r := by
    rw [sub_pow_char, mul_pow, htwoPow, hc] at hf
    apply htwo.mul_left_cancel
    linear_combination hf
  rw [pow_succ, add_pow_char, hr, htwoPow]
  linear_combination -hroot

private theorem norm_in_quotient (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (c : ZMod p) (hd : (c ^ 2 - 4) ^ (p / 2) = -1) :
    let q : (ZMod p)[X] := X ^ 2 - C c * X + 1
    (AdjoinRoot.root q + 2) ^ (p + 1) =
      5 + 2 * AdjoinRoot.of q c := by
  intro q
  have hq : q.natDegree = 2 := by
    dsimp [q]
    simpa only [map_neg, neg_mul, sub_eq_add_neg, C_1, one_mul] using
      (natDegree_quadratic (a := (1 : ZMod p)) (b := -c) (c := 1) one_ne_zero)
  let : CharP (AdjoinRoot q) p := charP_of_injective_ringHom
    (AdjoinRoot.of.injective_of_degree_ne_zero (f := q) (by
      rw [degree_eq_natDegree (by
        intro he
        simp [he] at hq), hq]
      decide)) p
  apply norm_of_trace p hp c hd
  have h := AdjoinRoot.eval₂_root q
  simpa [q, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow] using h

private theorem witness_two :
    kroneckerSym (((1 : ℕ) : ℤ) ^ 2 - 4) 2 = -1 ∧ selfridgeCongruences 2 1 := by
  constructor
  · norm_num [kroneckerSym, kroneckerAtTwo, Nat.prime_two.factorization]
  · unfold selfridgeCongruences
    constructor
    · let q := minusModulus 2 1
      have hz : (2 : AdjoinRoot q) = 0 := by
        simpa only [map_ofNat, map_zero] using
          congrArg (AdjoinRoot.of q) (show (2 : ZMod 2) = 0 by decide)
      have hroot : (AdjoinRoot.root q)^2 - AdjoinRoot.root q + 1 = 0 := by
        have h := AdjoinRoot.eval₂_root q
        change eval₂ (AdjoinRoot.of q) (AdjoinRoot.root q)
          (X^2 - C (1 : ZMod 2) * X + 1) = 0 at h
        simpa only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
          eval₂_one, map_one, one_mul] using h
      change (AdjoinRoot.root q + 2)^3 = 5 + 2 * (1 : AdjoinRoot q)
      have hfive : (5 : AdjoinRoot q) = 1 := by linear_combination 2 * hz
      rw [hz, hfive]
      simp only [add_zero, zero_mul]
      linear_combination (AdjoinRoot.root q + 1) * hroot - hz
    · let q := plusModulus 2 1
      have hz : (2 : AdjoinRoot q) = 0 := by
        simpa only [map_ofNat, map_zero] using
          congrArg (AdjoinRoot.of q) (show (2 : ZMod 2) = 0 by decide)
      have hroot : (AdjoinRoot.root q)^2 + AdjoinRoot.root q + 1 = 0 := by
        have h := AdjoinRoot.eval₂_root q
        change eval₂ (AdjoinRoot.of q) (AdjoinRoot.root q)
          (X^2 + C (1 : ZMod 2) * X + 1) = 0 at h
        simpa only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
          eval₂_one, map_one, one_mul] using h
      change (AdjoinRoot.root q + 2)^3 = 5 - 2 * (1 : AdjoinRoot q)
      have hfive : (5 : AdjoinRoot q) = 1 := by linear_combination 2 * hz
      rw [hz, hfive]
      simp only [add_zero, zero_mul, sub_zero]
      linear_combination (AdjoinRoot.root q - 1) * hroot

private theorem prime_has_witness {p : ℕ} (hp : p.Prime) :
    ∃ y : ℕ, 0 < y ∧ kroneckerSym ((y : ℤ)^2 - 4) p = -1 ∧ selfridgeCongruences p y := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases htwo : p = 2
  · subst p
    exact ⟨1, by decide, witness_two⟩
  obtain ⟨c, hc⟩ := exists_nonsquare_trace p htwo
  let y : ℕ := c.val + p
  have hy : (y : ZMod p) = c := by simp [y]
  have hleg : legendreSym p ((y : ℤ)^2 - 4) = -1 := by
    apply (legendreSym.eq_neg_one_iff p).mpr
    simpa [hy] using hc
  have hd : (c^2 - 4) ^ (p / 2) = -1 := by
    have h := legendreSym.eq_pow p ((y : ℤ)^2 - 4)
    simpa [hleg, hy] using h.symm
  refine ⟨y, by have := hp.pos; dsimp [y]; omega, ?_, ?_⟩
  · have hval : p.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro h
      exact htwo ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
    simpa [kroneckerSym, hp.ne_zero, hval, jacobiSym.legendreSym.to_jacobiSym] using hleg
  · unfold selfridgeCongruences
    constructor
    · have hd' : ((y : ZMod p)^2 - 4) ^ (p / 2) = -1 := by simpa only [hy] using hd
      have hn := norm_in_quotient p htwo (y : ZMod p) hd'
      dsimp only at hn
      rw [map_natCast] at hn
      exact hn
    · have hd' : ((-(y : ZMod p))^2 - 4) ^ (p / 2) = -1 := by
        simpa only [hy, neg_sq] using hd
      have hn := norm_in_quotient p htwo (-(y : ZMod p)) hd'
      dsimp only at hn
      have hq : (X^2 - C (-(y : ZMod p)) * X + 1) = plusModulus p y := by
        rw [plusModulus, map_neg, neg_mul, sub_neg_eq_add]
      rw [hq, map_neg, map_natCast, mul_neg, ← sub_eq_add_neg] at hn
      exact hn

/-- With squarefree modulus, the local constraints at distinct primes can be combined by CRT. -/
def H1 : Prop :=
  ∀ n y : ℕ, 1 < n → Squarefree n → 0 < y →
    kroneckerSym ((y : ℤ)^2 - 4) n = -1 →
    selfridgeCongruences n y → n.Prime

/-- Repeated prime factors require controlling the congruences modulo prime powers. -/
def H2 : Prop :=
  ∀ n y : ℕ, 1 < n → ¬ Squarefree n → 0 < y →
    kroneckerSym ((y : ℤ)^2 - 4) n = -1 →
    selfridgeCongruences n y → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205526.main := by
  intro h1 h2 n
  refine ⟨prime_has_witness, ?_⟩
  rintro ⟨y, hy, hsym, hcong⟩
  have hn : 1 < n := by
    by_contra! h
    interval_cases n
    · change (if (y : ℤ)^2 - 4 = 1 ∨ (y : ℤ)^2 - 4 = -1 then (1 : ℤ) else 0) = -1 at hsym
      split at hsym <;> norm_num at hsym
    · simp [kroneckerSym] at hsym
  by_cases hsf : Squarefree n
  · exact h1 n y hn hsf hy hsym hcong
  · exact (h2 n y hn hsf hy hsym hcong).elim

end OMA.R_oeis_a205526_R1
