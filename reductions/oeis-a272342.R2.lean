import OMAStatements.S_oeis_a272342

/-!
# Four-bit cubes with a leading exponent divisible by three

This reduction adds the condition that twice the second-smallest normalized
exponent is strictly less than one third of the leading exponent. The proof
uses a cube congruence and an upper bound on the cube root.

The normalization and the earlier gap estimates are adapted from A272342.R1
by @marbin2050. Source: https://oeis.org/A272342
-/

namespace OMA.R_oeis_a272342_R2

/-- The leading exponent is a multiple of three. -/
def H1 : Prop := ∀ y b c t : ℕ,
  Odd y → 0 < b → b < c → c < 3 * t → 2 * t + b + 2 ≤ c → b + 3 ≤ t →
  2 * b < t → y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ (3 * t) → False

/-- The leading exponent has remainder one modulo three. -/
def H2 : Prop := ∀ y b c d : ℕ,
  Odd y → 0 < b → b < c → c < d → 3 * b ≤ d → d % 3 = 1 →
  y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ d → y = 3

/-- The leading exponent has remainder two modulo three. -/
def H3 : Prop := ∀ y b c d : ℕ,
  Odd y → 0 < b → b < c → c < d → 3 * b ≤ d → d % 3 = 2 →
  y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ d → y = 3

lemma quadratic_odd (y : ℕ) : Odd (y ^ 2 + y + 1) := by
  rw [Nat.odd_iff]
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hy with hy | hy <;> simp [Nat.add_mod, Nat.pow_mod, hy]

lemma low_bit_dvd {y b c d : ℕ} (_hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (heq : y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ d) : 2 ^ b ∣ y - 1 := by
  have hy : 1 ≤ y := by
    by_contra h
    have : y = 0 := by omega
    have hz : y ^ 3 = 0 := by rw [this]; decide
    nlinarith [Nat.zero_le (2 ^ b), Nat.zero_le (2 ^ c), Nat.zero_le (2 ^ d)]
  have hfac : (y - 1) * (y ^ 2 + y + 1) = 2 ^ b + 2 ^ c + 2 ^ d := by
    have hsub : y - 1 + 1 = y := by omega
    nlinarith [heq]
  have hdiv : 2 ^ b ∣ (y - 1) * (y ^ 2 + y + 1) := by
    rw [hfac]
    exact dvd_add (dvd_add (dvd_refl _) (pow_dvd_pow 2 (by omega)))
      (pow_dvd_pow 2 (by omega))
  exact ((Nat.coprime_two_left.mpr (quadratic_odd y)).pow_left b).dvd_of_dvd_mul_right hdiv

lemma three_mul_low_bit_le_top {y b c d : ℕ} (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (heq : y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ d) : 3 * b ≤ d := by
  have hpb : 1 < 2 ^ b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hb
  have hy : 1 < y := by
    by_contra h
    have hle : y ^ 3 ≤ 1 := Nat.pow_le_pow_left (show y ≤ 1 by omega) 3
    nlinarith [Nat.zero_le (2 ^ c), Nat.zero_le (2 ^ d)]
  have hlow : 2 ^ b ≤ y - 1 := Nat.le_of_dvd (by omega) (low_bit_dvd hb hbc hcd heq)
  have hcube : 2 ^ (3 * b) < y ^ 3 := by
    calc
      2 ^ (3 * b) = (2 ^ b) ^ 3 := by rw [← pow_mul]; congr 1; omega
      _ < y ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hbc_pow : 2 * 2 ^ b ≤ 2 ^ c := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ c by omega)
    simpa [pow_succ, Nat.mul_comm] using this
  have hcd_pow : 2 * 2 ^ c ≤ 2 ^ d := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show c + 1 ≤ d by omega)
    simpa [pow_succ, Nat.mul_comm] using this
  have hupper : y ^ 3 < 2 ^ (d + 1) := by
    rw [heq, pow_succ]
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hcube.trans hupper)
  omega

lemma normalize (N a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (heq : N ^ 3 = 2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d) :
    ∃ k y b' c' d' : ℕ,
      Odd y ∧ 0 < b' ∧ b' < c' ∧ c' < d' ∧
      y ^ 3 = 1 + 2 ^ b' + 2 ^ c' + 2 ^ d' ∧ N ^ 3 = y ^ 3 * 8 ^ k := by
  have hN0 : N ≠ 0 := by
    have hpos : 0 < N ^ 3 := by rw [heq]; positivity
    intro h
    simp [h] at hpos
  obtain ⟨k, y, hy, hN⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  have hy0 : y ≠ 0 := by
    intro h
    exact hy.not_two_dvd_nat (by simp [h])
  let R := 1 + 2 ^ (b - a) + 2 ^ (c - a) + 2 ^ (d - a)
  have hRodd : Odd R := by
    exact ((odd_one.add_even (even_two.pow_of_ne_zero (by omega : b - a ≠ 0))).add_even
      (even_two.pow_of_ne_zero (by omega : c - a ≠ 0))).add_even
      (even_two.pow_of_ne_zero (by omega : d - a ≠ 0))
  have hba : (2 : ℕ) ^ b = 2 ^ a * 2 ^ (b - a) := by
    rw [← pow_add]
    congr 1
    omega
  have hca : (2 : ℕ) ^ c = 2 ^ a * 2 ^ (c - a) := by
    rw [← pow_add]
    congr 1
    omega
  have hda : (2 : ℕ) ^ d = 2 ^ a * 2 ^ (d - a) := by
    rw [← pow_add]
    congr 1
    omega
  have hfactor : N ^ 3 = 2 ^ a * R := by
    rw [heq, hba, hca, hda]
    dsimp [R]
    ring
  have hk : padicValNat 2 N = k := by
    rw [hN, padicValNat.mul (by positivity) hy0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hy.not_two_dvd_nat, Nat.add_zero]
  have hva := congrArg (padicValNat 2) hfactor
  rw [padicValNat.pow, hk, padicValNat.mul (by positivity) (by dsimp [R]; positivity),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hRodd.not_two_dvd_nat,
    Nat.add_zero] at hva
  have hnorm : y ^ 3 = R := by
    apply mul_left_cancel₀ (by positivity : (2 : ℕ) ^ a ≠ 0)
    calc
      2 ^ a * y ^ 3 = N ^ 3 := by
        rw [hN, mul_pow, ← pow_mul]
        congr 2
        omega
      _ = 2 ^ a * R := hfactor
  have hscale : N ^ 3 = y ^ 3 * 8 ^ k := by
    have hpow : ((2 : ℕ) ^ k) ^ 3 = 8 ^ k := by
      rw [← pow_mul, mul_comm k 3, pow_mul]
      norm_num
    rw [hN, mul_pow, hpow, mul_comm]
  exact ⟨k, y, b - a, c - a, d - a, hy, by omega, by omega, by omega, hnorm, hscale⟩

/-- A cube above `2^(3*t)` must reach the next integer cube. -/
lemma leading_cube_gap (y b c t : ℕ) (hbc : b < c)
    (heq : y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ (3 * t)) : 2 * t + 2 ≤ c := by
  have hp3 : ((2 : ℕ) ^ t) ^ 3 = 2 ^ (3 * t) := by
    rw [← pow_mul]
    congr 1
    omega
  have hy : 2 ^ t + 1 ≤ y := by
    by_contra h
    have hle : y ≤ 2 ^ t := by omega
    have hpow := Nat.pow_le_pow_left hle 3
    rw [hp3] at hpow
    have hlt : 2 ^ (3 * t) < y ^ 3 := by
      rw [heq]
      exact lt_add_of_pos_left _ (by positivity)
    exact (not_lt_of_ge hpow) hlt
  have hcube := Nat.pow_le_pow_left hy 3
  by_contra h
  have hc : c ≤ 2 * t + 1 := by omega
  have hb : b ≤ 2 * t := by omega
  have hp2 : (2 : ℕ) ^ (2 * t) = (2 ^ t) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  have hbpow : (2 : ℕ) ^ b ≤ (2 ^ t) ^ 2 := by
    rw [← hp2]
    exact Nat.pow_le_pow_right (by decide) hb
  have hcpow : (2 : ℕ) ^ c ≤ 2 * (2 ^ t) ^ 2 := by
    calc
      2 ^ c ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) hc
      _ = 2 * (2 ^ t) ^ 2 := by rw [pow_succ, hp2]; ring
  rw [← hp3] at heq
  have hpos : 0 < (2 : ℕ) ^ t := by positivity
  nlinarith

/-- The low binary bits force a larger jump above the leading cube. -/
lemma strengthened_gap (y b c t : ℕ) (hbc : b < c) (hcd : c < 3 * t)
    (heq : y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ (3 * t))
    (hbt : b ≤ t) (hlow : 2 ^ b ∣ y - 1) : 2 * t + b + 2 ≤ c := by
  have hgap := leading_cube_gap y b c t hbc heq
  have ht : 3 ≤ t := by omega
  have hA : 8 ≤ (2 : ℕ) ^ t := by
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ht
  have hp3 : ((2 : ℕ) ^ t) ^ 3 = 2 ^ (3 * t) := by
    rw [← pow_mul]
    congr 1
    omega
  have hp2 : (2 : ℕ) ^ (2 * t) = (2 ^ t) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  have hc4 : 4 * ((2 : ℕ) ^ t) ^ 2 ≤ 2 ^ c := by
    calc
      4 * (2 ^ t) ^ 2 = 2 ^ (2 * t + 2) := by rw [pow_add, hp2]; ring
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hgap
  have hnotnext : y ≠ 2 ^ t + 1 := by
    intro h
    rw [h, ← hp3] at heq
    nlinarith [Nat.zero_le ((2 : ℕ) ^ b), Nat.mul_le_mul_left ((2 : ℕ) ^ t) hA]
  have hylower : 2 ^ t + 1 ≤ y := by
    by_contra h
    have hle : y ≤ 2 ^ t := by omega
    have hpow := Nat.pow_le_pow_left hle 3
    rw [hp3] at hpow
    have hlt : 2 ^ (3 * t) < y ^ 3 := by
      rw [heq]
      exact lt_add_of_pos_left _ (by positivity)
    exact (not_lt_of_ge hpow) hlt
  have hdiff : 2 ^ b ∣ y - 1 - 2 ^ t :=
    Nat.dvd_sub hlow (Nat.pow_dvd_pow 2 hbt)
  have hdiffpos : 0 < y - 1 - 2 ^ t := by omega
  have hstep := Nat.le_of_dvd hdiffpos hdiff
  have hjump : 2 ^ t + 2 ^ b + 1 ≤ y := by omega
  have hcube := Nat.pow_le_pow_left hjump 3
  by_contra h
  have hc : c ≤ 2 * t + b + 1 := by omega
  have hcpow : (2 : ℕ) ^ c ≤ 2 * (2 ^ t) ^ 2 * 2 ^ b := by
    calc
      2 ^ c ≤ 2 ^ (2 * t + b + 1) := Nat.pow_le_pow_right (by decide) hc
      _ = 2 * (2 ^ t) ^ 2 * 2 ^ b := by rw [pow_succ, pow_add, hp2]; ring
  have hB : (2 : ℕ) ^ b ≤ (2 ^ t) ^ 2 * 2 ^ b := by
    have hsq : 1 ≤ ((2 : ℕ) ^ t) ^ 2 := Nat.succ_le_iff.mpr (by positivity)
    simpa only [one_mul] using Nat.mul_le_mul_right ((2 : ℕ) ^ b) hsq
  have hexpand : ((2 : ℕ) ^ t + 2 ^ b + 1) ^ 3 =
      (2 ^ t) ^ 3 + 3 * (2 ^ t) ^ 2 * 2 ^ b + 1 +
        (3 * (2 ^ t) ^ 2 + 3 * 2 ^ t * (2 ^ b) ^ 2 +
          6 * 2 ^ t * 2 ^ b + 3 * 2 ^ t + (2 ^ b) ^ 3 + 3 * (2 ^ b) ^ 2 + 3 * 2 ^ b) := by
    ring
  have hextra : 0 < 3 * ((2 : ℕ) ^ t) ^ 2 + 3 * 2 ^ t * (2 ^ b) ^ 2 +
      6 * 2 ^ t * 2 ^ b + 3 * 2 ^ t + (2 ^ b) ^ 3 + 3 * (2 ^ b) ^ 2 + 3 * 2 ^ b := by
    positivity
  rw [hexpand] at hcube
  rw [← hp3] at heq
  nlinarith

/-! When the leading exponent is `3*t`, the second-smallest exponent satisfies `2*b < t`.
The cube lies between `X^3` and `2*X^3` with `X = 2^t`, so `3*y < 4*X`.
If `t ≤ 2*b`, write `y = X + 1 + u` with `2^b ∣ u`. Modulo `X` the cube
then equals `1 + 3*u`. Both this value and `1 + 2^b` are less than `X`.
Their equality forces `3*u = 2^b`, which contradicts `2^b ∣ u`.
-/
private lemma doubled_exponent_lt (y b c t : ℕ) (hb : 0 < b) (hbc : b < c)
    (hct : c < 3 * t) (hbt : b + 3 ≤ t) (htc : t ≤ c)
    (h : y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ (3 * t)) : 2 * b < t := by
  by_contra! ht
  let X : ℕ := 2 ^ t
  let B : ℕ := 2 ^ b
  have hX : 0 < X := by dsimp [X]; positivity
  have hB : 1 < B := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hb
  have hcube : X ^ 3 = 2 ^ (3 * t) := by
    dsimp [X]
    rw [← pow_mul, mul_comm]
  have hbpow : 2 * B ≤ 2 ^ c := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ c by omega)
    simpa [B, pow_succ, mul_comm] using h'
  have hcpow : 2 * 2 ^ c ≤ X ^ 3 := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show c + 1 ≤ 3 * t by omega)
    simpa [hcube, pow_succ, mul_comm] using h'
  have hexp : y ^ 3 = 1 + B + 2 ^ c + X ^ 3 := by simpa [B, hcube] using h
  have hyl : X < y := by
    by_contra! hle
    have hycube := Nat.pow_le_pow_left hle 3
    omega
  have hyu : 3 * y < 4 * X := by
    by_contra! hle
    have hycube := Nat.pow_le_pow_left hle 3
    norm_num [mul_pow] at hycube
    omega
  let u : ℕ := y - X - 1
  have hy : y = X + (1 + u) := by dsimp [u]; omega
  have hBX : B ∣ X := pow_dvd_pow 2 (by omega)
  have hBu : B ∣ u := by
    have hd := low_bit_dvd hb hbc hct h
    simpa [u, Nat.sub_sub, Nat.add_comm] using (Nat.dvd_sub hd hBX : B ∣ y - 1 - X)
  have hXu : X ∣ u ^ 2 := by
    exact (pow_dvd_pow 2 ht).trans (by simpa [B, ← pow_mul, mul_comm] using pow_dvd_pow_of_dvd hBu 2)
  have hx0 : X ≡ 0 [MOD X] := (dvd_refl X).modEq_zero_nat
  have hux : y ≡ 1 + u [MOD X] := by rw [hy]; simp [Nat.ModEq]
  have hpoly : (1 + u) ^ 3 = (1 + 3 * u) + u ^ 2 * (3 + u) := by ring
  have hmul : X ∣ u ^ 2 * (3 + u) := hXu.mul_right _
  have hlin : (1 + u) ^ 3 ≡ 1 + 3 * u [MOD X] := by
    rw [hpoly]
    simpa using hmul.modEq_zero_nat.add_left (1 + 3 * u)
  have hc0 : 2 ^ c ≡ 0 [MOD X] := (pow_dvd_pow 2 htc).modEq_zero_nat
  have hd0 : X ^ 3 ≡ 0 [MOD X] := by simpa using hx0.pow 3
  have hrem : y ^ 3 ≡ 1 + B [MOD X] := by
    rw [hexp]
    simpa using ((hc0.add_left (1 + B)).add hd0)
  have hless : 1 + B < X := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ t by omega)
    have h'' : 2 * B ≤ X := by simpa [B, X, pow_succ, mul_comm] using h'
    omega
  have hlinear : 1 + 3 * u = 1 + B :=
    ((hux.pow 3).trans hlin).symm.trans hrem |>.eq_of_lt_of_lt (by omega) hless
  obtain ⟨r, hr⟩ := hBu
  have heq : B * (3 * r) = B * 1 := by
    calc
      B * (3 * r) = 3 * (B * r) := by ring
      _ = 3 * u := by rw [hr]
      _ = B * 1 := by omega
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) heq
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a272342.main := by
  intro h1 h2 h3 N hN
  obtain ⟨a, b, c, d, hab, hbc, hcd, heq⟩ := hN
  obtain ⟨k, y, b, c, d, hy, hb, hbc, hcd, heq, hscale⟩ :=
    normalize N a b c d hab hbc hcd heq
  have hlow := low_bit_dvd hb hbc hcd heq
  have htop := three_mul_low_bit_le_top hb hbc hcd heq
  have hy3 : y = 3 := by
    by_cases hd : d % 3 = 0
    · have hdt : d = 3 * (d / 3) := by omega
      have heq' : y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ (3 * (d / 3)) := by
        simpa only [← hdt] using heq
      have hstrong := strengthened_gap y b c (d / 3) hbc (by omega) heq' (by omega) hlow
      have htight := doubled_exponent_lt y b c (d / 3) hb hbc (by omega) (by omega) (by omega) heq'
      exact False.elim (h1 y b c (d / 3) hy hb hbc (by omega) hstrong (by omega) htight heq')
    · by_cases hd1 : d % 3 = 1
      · exact h2 y b c d hy hb hbc hcd htop hd1 heq
      · exact h3 y b c d hy hb hbc hcd htop (by omega) heq
  exact ⟨k, by simpa [hy3, OMA.S_oeis_a272342.a272342] using hscale⟩

end OMA.R_oeis_a272342_R2
