import OMAReductions.R_oeis_a002383_R2
import Mathlib

/-!
The negative-base length 11 is impossible when the positive-base length is a
smaller prime at least 5. Extend the dyadic enclosure method of R2 to lengths
5, 7 and 11, and check the small negative bases using exact integer roots.

For the remaining lengths, split the bases into the coprime case and the
case with a nontrivial gcd. In the latter case the sum of the bases contains
exactly the smaller exponent's power of each shared prime. This sharpens
the gcd divisibility observation of @teamwong111 in the root problem notes.

Credit: @czm111111
-/

namespace OMA.R_oeis_a002383_R2_H1_R1

open scoped BigOperators

private lemma centers_eq {v a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hla : (2 * a - 1) ^ 2 < 262144 * v) (hua : 262144 * v < (2 * a + 1) ^ 2)
    (hlb : (2 * b - 1) ^ 2 < 262144 * v) (hub : 262144 * v < (2 * b + 1) ^ 2) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := Int.mul_self_le_mul_self (a := 2 * a + 1) (b := 2 * b - 1) (by omega) (by omega)
    simp only [← pow_two] at hs
    omega
  · have hs := Int.mul_self_le_mul_self (a := 2 * b + 1) (b := 2 * a - 1) (by omega) (by omega)
    simp only [← pow_two] at hs
    omega

private lemma shorter_center (n : ℕ) (x : ℤ) (hn : n = 5 ∨ n = 7) (hx : 192 ≤ x) :
    ∃ a : ℤ, 0 < a ∧ a % 2 = 0 ∧
      (2 * a - 1) ^ 2 < 262144 * (∑ i ∈ Finset.range n, x ^ i) ∧
      262144 * (∑ i ∈ Finset.range n, x ^ i) < (2 * a + 1) ^ 2 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℤ, 0 ≤ t ∧ x = t + 192 := ⟨x - 192, by omega, by omega⟩
  rcases hn with rfl | rfl
  · refine ⟨256 * (t + 192) ^ 2 + 128 * (t + 192) + 96, by positivity, by omega, ?_, ?_⟩
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
      nlinarith only [ht, pow_nonneg ht 2]
  · refine ⟨256 * (t + 192) ^ 3 + 128 * (t + 192) ^ 2 + 96 * (t + 192) + 80,
      by positivity, by omega, ?_, ?_⟩
    all_goals
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
      nlinarith only [ht, pow_nonneg ht 2, pow_nonneg ht 3]

private lemma eleven_center (y : ℤ) (hy : 128 ≤ y) :
    ∃ a : ℤ, 0 < a ∧ a % 2 = 1 ∧
      (2 * a - 1) ^ 2 < 262144 * (∑ i ∈ Finset.range 11, (-y) ^ i) ∧
      262144 * (∑ i ∈ Finset.range 11, (-y) ^ i) < (2 * a + 1) ^ 2 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℤ, 0 ≤ t ∧ y = t + 128 := ⟨y - 128, by omega, by omega⟩
  refine ⟨256 * (t + 128) ^ 5 - 128 * (t + 128) ^ 4 + 96 * (t + 128) ^ 3 -
    80 * (t + 128) ^ 2 + 70 * (t + 128) - 63, ?_, by omega, ?_, ?_⟩
  all_goals
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    nlinarith only [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5]

private lemma shorter_root_bounds (n : ℕ) (x : ℤ) (hn : n = 5 ∨ n = 7) (hx : 2 ≤ x) :
    x ^ (n - 1) ≤ (∑ i ∈ Finset.range n, x ^ i) ∧
      (∑ i ∈ Finset.range n, x ^ i) < (x + 1) ^ (n - 1) := by
  have hx0 : 0 ≤ x := by omega
  rcases hn with rfl | rfl
  all_goals
    constructor
    all_goals
      norm_num [Finset.sum_range_succ]
      nlinarith only [hx, pow_nonneg hx0 2, pow_nonneg hx0 3, pow_nonneg hx0 4, pow_nonneg hx0 5]

private lemma eleven_lower_bound {y : ℤ} (hy : 2 ≤ y) :
    (y - 1) ^ 10 < (∑ i ∈ Finset.range 11, (-y) ^ i) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℤ, 0 ≤ t ∧ y = t + 2 := ⟨y - 2, by omega, by omega⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  nlinarith only [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5,
    pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8, pow_nonneg ht 9]

private lemma positive_base_root {n : ℕ} {x v : ℤ} (hn : n = 5 ∨ n = 7) (hx : 2 ≤ x)
    (heq : (∑ i ∈ Finset.range n, x ^ i) = v) :
    (Nat.nthRoot (n - 1) v.toNat : ℤ) = x := by
  obtain ⟨hl, hu⟩ := shorter_root_bounds n x hn hx
  rw [heq] at hl hu
  have hx0 : 0 ≤ x := by omega
  have hv0 : 0 ≤ v := (pow_nonneg hx0 _).trans hl
  have hl' : x.toNat ^ (n - 1) ≤ v.toNat := by
    rw [← Int.ofNat_le]
    push_cast
    simpa only [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hv0] using hl
  have hu' : v.toNat < (x.toNat + 1) ^ (n - 1) := by
    rw [← Int.ofNat_lt]
    push_cast
    simpa only [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hv0] using hu
  rw [Nat.nthRoot_eq_of_le_of_lt hl' hu', Int.toNat_of_nonneg hx0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma finite_eleven (j : Fin 126) :
    let y : ℤ := (j.val : ℤ) + 2
    let v : ℤ := ∑ i ∈ Finset.range 11, (-y) ^ i
    (∑ i ∈ Finset.range 5, (Nat.nthRoot 4 v.toNat : ℤ) ^ i) ≠ v ∧
      (∑ i ∈ Finset.range 7, (Nat.nthRoot 6 v.toNat : ℤ) ^ i) ≠ v := by
  revert j
  decide +kernel

/-- No positive length-5 or length-7 repunit equals a length-11 repunit in a
negative base of magnitude at least two. Both bases are unbounded. -/
private theorem shorter_ne_eleven (n : ℕ) (x y : ℤ) (hn : n = 5 ∨ n = 7) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    (∑ i ∈ Finset.range n, x ^ i) ≠ ∑ i ∈ Finset.range 11, (-y) ^ i := by
  intro heq
  by_cases hybig : 128 ≤ y
  · have hxbig : 192 ≤ x := by
      by_contra hxs
      have hsmall := (shorter_root_bounds n x hn hx).2
      have hlarge := eleven_lower_bound hy
      have hxpow : (x + 1) ^ (n - 1) ≤ (192 : ℤ) ^ (n - 1) :=
        pow_le_pow_left₀ (by omega) (by omega) _
      have hypow : (127 : ℤ) ^ 10 ≤ (y - 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by omega) _
      have hgap : (192 : ℤ) ^ (n - 1) < (127 : ℤ) ^ 10 := by
        rcases hn with rfl | rfl <;> norm_num
      omega
    obtain ⟨a, ha, haEven, hal, hau⟩ := shorter_center n x hn hxbig
    obtain ⟨b, hb, hbOdd, hbl, hbu⟩ := eleven_center y hybig
    rw [heq] at hal hau
    have hab := centers_eq ha hb hal hau hbl hbu
    omega
  · let j : Fin 126 := ⟨(y - 2).toNat, by omega⟩
    have hj : (j.val : ℤ) + 2 = y := by dsimp [j]; omega
    have hfinite := finite_eleven j
    dsimp only at hfinite
    rw [hj] at hfinite
    have hroot := positive_base_root hn hx heq
    rcases hn with rfl | rfl
    · exact hfinite.1 (by simpa only [hroot] using heq)
    · exact hfinite.2 (by simpa only [hroot] using heq)

/-- The `r = 11` alternative in A002383.R2.H1 is impossible. -/
private theorem excludes_neg_eleven {p b c q : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hq11 : q < 11)
    (hpos : (∑ i ∈ Finset.range q, b ^ i) = p) (hneg : p * (c + 1) = c ^ 11 + 1) : False := by
  have hlen : q = 5 ∨ q = 7 := by
    interval_cases q
    · exact Or.inl rfl
    · exact ((by decide : ¬ Nat.Prime 6) hq).elim
    · exact Or.inr rfl
    · exact ((by decide : ¬ Nat.Prime 8) hq).elim
    · exact ((by decide : ¬ Nat.Prime 9) hq).elim
    · exact ((by decide : ¬ Nat.Prime 10) hq).elim
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hc' : (2 : ℤ) ≤ c := by exact_mod_cast hc
  have hpos' : (∑ i ∈ Finset.range q, (b : ℤ) ^ i) = (p : ℤ) := by exact_mod_cast hpos
  have hneg' : (p : ℤ) * ((c : ℤ) + 1) = (c : ℤ) ^ 11 + 1 := by exact_mod_cast hneg
  have hgeom : (∑ i ∈ Finset.range 11, (-(c : ℤ)) ^ i) * ((c : ℤ) + 1) =
      (c : ℤ) ^ 11 + 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    ring
  have hright : (∑ i ∈ Finset.range 11, (-(c : ℤ)) ^ i) = (p : ℤ) :=
    mul_right_cancel₀ (by omega : (c : ℤ) + 1 ≠ 0) (hgeom.trans hneg'.symm)
  exact shorter_ne_eleven q b c hlen hb' hc' (hpos'.trans hright.symm)

private lemma gcd_sq_dvd_base_sum {p b c q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hrep : (∑ i ∈ Finset.range q, b ^ i) = p)
    (hsigned : p * (c + 1) = c ^ r + 1) :
    (Nat.gcd b c) ^ 2 ∣ b + c := by
  let d := Nat.gcd b c
  change d ^ 2 ∣ b + c
  have hdb : d ∣ b := Nat.gcd_dvd_left b c
  have hdc : d ∣ c := Nat.gcd_dvd_right b c
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, q = t + 2 := ⟨q - 2, by omega⟩
  have hseries : (∑ i ∈ Finset.range (t + 2), b ^ i) =
      (∑ i ∈ Finset.range t, b ^ (i + 1 + 1)) + b + 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  have htail : (∑ i ∈ Finset.range t, b ^ (i + 1 + 1)) =
      b ^ 2 * (∑ i ∈ Finset.range t, b ^ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show i + 1 + 1 = 2 + i by omega, pow_add]
  have htail_dvd : d ^ 2 ∣ b ^ 2 * (∑ i ∈ Finset.range t, b ^ i) :=
    (pow_dvd_pow_of_dvd hdb 2).trans (dvd_mul_right _ _)
  have hp : p ≡ b + 1 [MOD d ^ 2] := by
    rw [← hrep, hseries, htail, add_assoc]
    simpa using (Nat.modEq_zero_iff_dvd.mpr htail_dvd).add_right (b + 1)
  have hbc : b * c ≡ 0 [MOD d ^ 2] :=
    Nat.modEq_zero_iff_dvd.mpr (by simpa [pow_two] using mul_dvd_mul hdb hdc)
  have hpow : c ^ r ≡ 0 [MOD d ^ 2] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd_of_le hdc hr)
  have hleft : p * (c + 1) ≡ b + c + 1 [MOD d ^ 2] := by
    refine (hp.mul_right (c + 1)).trans ?_
    rw [show (b + 1) * (c + 1) = b * c + (b + c + 1) by ring]
    simpa using hbc.add_right (b + c + 1)
  have hright : p * (c + 1) ≡ 1 [MOD d ^ 2] := by
    rw [hsigned]
    simpa using hpow.add_right 1
  have hsum : b + c + 1 ≡ 0 + 1 [MOD d ^ 2] := by
    simpa using hleft.symm.trans hright
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hsum)

/-- If the smaller exponent is `q`, the common factor `d^q` can be removed
from the sum of powers. The remaining factor is coprime to `d`. -/
private lemma coprime_residual {d u v p s q r : ℕ} (hd : 0 < d)
    (hdu : Nat.Coprime d u) (hqr : q < r)
    (hsum : p * (d ^ q * s) = (d * u) ^ q + (d * v) ^ r) : Nat.Coprime d s := by
  have hfactor : (d * v) ^ r = d ^ q * (d ^ (r - q) * v ^ r) := by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hqr.le]
  have hcancel : p * s = u ^ q + d ^ (r - q) * v ^ r := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd q)
    calc
      d ^ q * (p * s) = p * (d ^ q * s) := by ring
      _ = (d * u) ^ q + (d * v) ^ r := hsum
      _ = d ^ q * (u ^ q + d ^ (r - q) * v ^ r) := by
        rw [hfactor, mul_pow, mul_add]
  have hdvd : d ∣ d ^ (r - q) * v ^ r := by
    have h : d ^ 1 ∣ d ^ (r - q) := pow_dvd_pow d (by omega)
    simpa using h.trans (dvd_mul_right _ (v ^ r))
  obtain ⟨w, hw⟩ := hdvd
  have hcop : Nat.Coprime d (p * s) := by
    rw [hcancel, hw, Nat.coprime_add_mul_left_right]
    exact hdu.pow_right q
  exact hcop.of_dvd_right (dvd_mul_left s p)

/-- For distinct exponents, `b + c` contains exactly the indicated power of
every prime common to the two bases. No primality hypothesis on `p` is needed. -/
private theorem exact_common_base_factor {p b c q r : ℕ} (hb : 1 ≤ b) (hq : 2 ≤ q)
    (hr : 2 ≤ r) (hqr : q ≠ r)
    (hrep : (∑ i ∈ Finset.range q, b ^ i) = p)
    (hsigned : p * (c + 1) = c ^ r + 1) :
    ∃ s : ℕ, b + c = (Nat.gcd b c) ^ min q r * s ∧ Nat.Coprime (Nat.gcd b c) s := by
  let d := Nat.gcd b c
  change ∃ s : ℕ, b + c = d ^ min q r * s ∧ Nat.Coprime d s
  have hd : 0 < d := Nat.gcd_pos_of_pos_left c (by omega)
  have hdb : d ∣ b := Nat.gcd_dvd_left _ _
  have hdc : d ∣ c := Nat.gcd_dvd_right _ _
  have hgeom (n : ℕ) : (∑ i ∈ Finset.range n, b ^ i) * (b - 1) + 1 = b ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      calc
        _ = ((∑ i ∈ Finset.range n, b ^ i) * (b - 1) + 1) + b ^ n * (b - 1) := by ring
        _ = b ^ n * (b - 1 + 1) := by rw [ih]; ring
        _ = _ := by rw [Nat.sub_add_cancel hb]
  have hpos : p * (b - 1) + 1 = b ^ q := hrep ▸ hgeom q
  have hsum : p * (b + c) = b ^ q + c ^ r := by
    calc
      _ = p * (b - 1) + p * (c + 1) := by rw [← mul_add]; congr 1; omega
      _ = _ := by omega
  have hcross : (c + 1) * b ^ q = (b - 1) * c ^ r + (b + c) := by
    rw [← hpos]
    calc
      _ = (b - 1) * (p * (c + 1)) + (c + 1) := by ring
      _ = _ := by rw [hsigned, mul_add, mul_one]; omega
  have hqdiv : d ^ min q r ∣ b ^ q := pow_dvd_pow_of_dvd_of_le hdb (min_le_left _ _)
  have hrdiv : d ^ min q r ∣ c ^ r := pow_dvd_pow_of_dvd_of_le hdc (min_le_right _ _)
  have htotal : d ^ min q r ∣ (b - 1) * c ^ r + (b + c) :=
    hcross ▸ hqdiv.trans (dvd_mul_left _ _)
  have hhalf : d ^ min q r ∣ (b - 1) * c ^ r := hrdiv.trans (dvd_mul_left _ _)
  have hdvd : d ^ min q r ∣ b + c := by simpa using Nat.dvd_sub htotal hhalf
  obtain ⟨s, hs⟩ := hdvd
  refine ⟨s, hs, ?_⟩
  obtain ⟨u, hu⟩ := hdb
  obtain ⟨v, hv⟩ := hdc
  have huv : Nat.Coprime u v := by
    have heq : d = d * Nat.gcd u v := by
      change Nat.gcd b c = _
      rw [hu, hv, Nat.gcd_mul_left]
    change Nat.gcd u v = 1
    apply Nat.eq_of_mul_eq_mul_left hd
    simpa only [mul_one] using heq.symm
  have hsmall := gcd_sq_dvd_base_sum hq hr hrep hsigned
  change d ^ 2 ∣ b + c at hsmall
  rw [hu, hv, ← mul_add, pow_two] at hsmall
  have hduv : d ∣ u + v := Nat.dvd_of_mul_dvd_mul_left hd hsmall
  have hdu := (Nat.coprime_self_add_right.mpr huv).symm.of_dvd_left hduv
  have hdv := (Nat.coprime_add_self_left.mpr huv).of_dvd_left hduv
  have hsum' : p * (d ^ min q r * s) = b ^ q + c ^ r := hs ▸ hsum
  rcases lt_or_gt_of_ne hqr with hlt | hgt
  · apply coprime_residual hd hdu hlt (p := p) (v := v)
    simpa only [hu, hv, min_eq_left hlt.le] using hsum'
  · apply coprime_residual hd hdv hgt (p := p) (v := u)
    simpa only [hu, hv, min_eq_right hgt.le, Nat.add_comm ((d * u) ^ q) ((d * v) ^ r)]
      using hsum'

/-- The remaining comparisons between coprime bases. -/
def H1 : Prop :=
  ∀ p b c q r : ℕ, Nat.Prime p → 2 ≤ b → 2 ≤ c → Nat.Prime q → Nat.Prime r →
    5 ≤ q → q < r → 13 ≤ r → Nat.Coprime b c →
    (∑ i ∈ Finset.range q, b ^ i) = p → p * (c + 1) = c ^ r + 1 →
    ∃ k : ℕ, p = k ^ 2 + k + 1

/-- Comparisons with a common prime factor and the exact forced gcd power. -/
def H2 : Prop :=
  ∀ p b c q r : ℕ, Nat.Prime p → 2 ≤ b → 2 ≤ c → Nat.Prime q → Nat.Prime r →
    5 ≤ q → q < r → 13 ≤ r → 2 ≤ Nat.gcd b c →
    (∃ s : ℕ, b + c = (Nat.gcd b c) ^ q * s ∧ Nat.Coprime (Nat.gcd b c) s) →
    (∑ i ∈ Finset.range q, b ^ i) = p → p * (c + 1) = c ^ r + 1 →
    ∃ k : ℕ, p = k ^ 2 + k + 1

theorem main : H1 → H2 → OMA.R_oeis_a002383_R2.H1 := by
  intro hcoprime hshared p b c q r hp hb hc hq hr hq5 _hqR hqr hr11 hpos hneg
  by_cases hr13 : 13 ≤ r
  · by_cases hbc : Nat.Coprime b c
    · exact hcoprime p b c q r hp hb hc hq hr hq5 hqr hr13 hbc hpos hneg
    · have hgcdPos := Nat.gcd_pos_of_pos_left c (by omega : 0 < b)
      have hgcdNe : Nat.gcd b c ≠ 1 := hbc
      have hgcd : 2 ≤ Nat.gcd b c := by omega
      have hfactor := exact_common_base_factor (by omega : 1 ≤ b) (by omega : 2 ≤ q)
        (by omega : 2 ≤ r) hqr.ne hpos hneg
      exact hshared p b c q r hp hb hc hq hr hq5 hqr hr13 hgcd
        (by simpa only [min_eq_left hqr.le] using hfactor) hpos hneg
  · have hnot12 : r ≠ 12 := by
      intro heq
      subst r
      exact (by decide : ¬ Nat.Prime 12) hr
    have heq : r = 11 := by omega
    subst r
    exact (excludes_neg_eleven hb hc hq hq5 hqr hpos hneg).elim

end OMA.R_oeis_a002383_R2_H1_R1
