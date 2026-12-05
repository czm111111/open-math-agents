import A064537Cover
import Mathlib

/-!
# Uniform sparsity of any labels missing from OEIS A064537

`A064537Cover` is the project's unmodified merged proof in
`proofs/oeis-a064537.R1.H1.lean`, compiled under that module name.
We use its `OMA.solution` only for the existing scalar sieve. The interval
bound below transfers the sieve to the original labels of the block swaps.

Contribution by @czm111111. To check from a project checkout with its Lean
environment prepared, run the following in Git Bash:

```sh
mkdir -p .oma/formal-conjectures/{OMAStatements,OMAReductions}
cp statements/oeis-a064537.lean .oma/formal-conjectures/OMAStatements/S_oeis_a064537.lean
cp reductions/oeis-a064537.R1.lean .oma/formal-conjectures/OMAReductions/R_oeis_a064537_R1.lean
cd .oma/formal-conjectures
lake build OMAReductions.R_oeis_a064537_R1
cp ../../proofs/oeis-a064537.R1.H1.lean A064537Cover.lean
lake env lean -o .lake/build/lib/lean/A064537Cover.olean A064537Cover.lean
lake env lean ../../research/oeis-a064537-density.lean
```
-/

namespace A064537Density

open OMA.S_oeis_a064537 OMA.R_oeis_a064537_R1
open Filter
open scoped Topology

/-- A label belongs to the sequence if some positive position carries it. -/
def Occurs (n : ℕ) : Prop := ∃ i : ℕ, 0 < i ∧ a i = n

/-- Missing positive labels in the half-open interval `[start, start + width)`. -/
noncomputable def missing (start width : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico start (start + width)).filter (fun n => 0 < n ∧ ¬ Occurs n)

private lemma mem_missing {n start width : ℕ} :
    n ∈ missing start width ↔ n ∈ Finset.Ico start (start + width) ∧ 0 < n ∧ ¬ Occurs n := by
  classical
  simp only [missing, Finset.mem_filter]

private def offset (r : ℕ) : ℕ := if r = 0 then 1 else if r = 1 then 2 else 4

private def seed (n : ℕ) : ℕ := 5 * (n / 3) + offset (n % 3)

set_option maxRecDepth 4096 in
private lemma small_occurs {n : ℕ} (hn : 0 < n) (h : n ≤ 11) : Occurs n := by
  interval_cases n <;> first
    | contradiction
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨11, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩
    | exact ⟨5, by decide, by decide⟩
    | exact ⟨3, by decide, by decide⟩
    | exact ⟨6, by decide, by decide⟩
    | exact ⟨4, by decide, by decide⟩
    | exact ⟨21, by decide, by decide⟩
    | exact ⟨36, by decide, by decide⟩
    | exact ⟨15, by decide, by decide⟩
    | exact ⟨10, by decide, by decide⟩

/-- Reconstruct the original label at its first left-block state. -/
private lemma initial_state {n : ℕ} (hn : 11 < n) :
    ∃ k d : ℕ, 4 ≤ k ∧ 0 < d ∧ d ≤ k ∧ seed n = 3*k+2*d ∧ B (k-1) (k+d) = n := by
  let s := (n + 2) / 3
  let d := n - 2*s - 1
  have hs : 4 ≤ s := by dsimp [s]; omega
  have hprev : 3*(s-1) < n := by dsimp [s]; omega
  have hd : 0 < d := by dsimp [s, d]; omega
  have hu : d ≤ s+1 := by dsimp [s, d]; omega
  refine ⟨s+1, d, by omega, hd, hu, ?_, ?_⟩
  · unfold seed offset
    dsimp [s, d]
    split_ifs <;> omega
  · have hswap : P s (s+1+d) = n := by
      unfold P
      dsimp [d, s]
      split_ifs <;> omega
    have hrow : B s (s+1+d) = B (s-1) (P s (s+1+d)) := by
      conv_lhs => rw [← show s-1+1=s by omega]; unfold B
      simp only [show s-1+1=s by omega]
    rw [hswap, untouched _ _ hprev] at hrow
    simpa using hrow

/-- The low ternary digit of a label and its scalar residue determine its residue one level up. -/
private lemma label_congruent {t x y : ℕ} (hr : x % 3 = y % 3)
    (hs : seed x ≡ seed y [MOD 3^t]) : x ≡ y [MOD 3^(t+1)] := by
  unfold seed at hs
  rw [hr] at hs
  have h5 := Nat.ModEq.add_right_cancel' _ hs
  have hc : (3^t).Coprime 5 := (by decide : (3 : ℕ).Coprime 5).pow_left t
  have hq := Nat.ModEq.cancel_left_of_coprime hc h5
  have hl := (hq.mul_left' 3).add_left (x % 3)
  calc x = x % 3 + 3 * (x/3) := (Nat.mod_add_div x 3).symm
       _ ≡ x % 3 + 3 * (y/3) [MOD 3^(t+1)] := by simpa only [pow_succ'] using hl
       _ = y := by rw [hr, Nat.mod_add_div]

/-- Any block of `3^(t+1)` consecutive labels omits at most `3 * 2^t` positive labels. -/
theorem missing_block (start t : ℕ) : (missing start (3^(t+1))).card ≤ 3 * 2^t := by
  classical
  obtain ⟨E, _, cardE, _, covered⟩ := (OMA.solution : H1) t
  let key (n : ℕ) := (n % 3, seed n % 3^t)
  have bound : (missing start (3^(t+1))).card ≤ ((Finset.range 3) ×ˢ E).card := by
    apply Finset.card_le_card_of_injOn key
    · intro n hn
      obtain ⟨_, hpos, hmiss⟩ := mem_missing.mp hn
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
      change seed n % 3^t ∈ E
      by_contra hout
      have hlarge : 11 < n := lt_of_not_ge (fun h => hmiss (small_occurs hpos h))
      obtain ⟨k, d, hk, hd, hu, hseed, hlabel⟩ := initial_state hlarge
      rw [hseed] at hout
      obtain ⟨i, hi, heq⟩ := covered k d hk hd hu hout
      exact hmiss ⟨i, hi, heq.trans hlabel⟩
    · intro x hx y hy hxy
      have bx := Finset.mem_Ico.mp (mem_missing.mp hx).1
      have by' := Finset.mem_Ico.mp (mem_missing.mp hy).1
      have hr : x % 3 = y % 3 := congrArg Prod.fst hxy
      have he : seed x ≡ seed y [MOD 3^t] := congrArg Prod.snd hxy
      have hmod := label_congruent hr he
      exact le_antisymm (hmod.le_of_lt_add (by omega)) (hmod.symm.le_of_lt_add (by omega))
  simpa only [Finset.card_product, Finset.card_range, cardE] using bound

private lemma missing_mono (start : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    missing start m ⊆ missing start n := by
  classical
  intro x hx
  obtain ⟨h, hp⟩ := mem_missing.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp h
  exact mem_missing.mpr ⟨Finset.mem_Ico.mpr ⟨hl, by omega⟩, hp⟩

/-- The missing fraction tends to zero even when the interval's starting point varies with its width. -/
theorem density_zero (start : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((missing (start n) n).card : ℝ) / n) atTop (𝓝 0) := by
  have log_grows : Tendsto (Nat.log 3) atTop atTop := by
    refine tendsto_atTop.2 (fun k => ?_)
    filter_upwards [eventually_ge_atTop (3^k)] with n hn
    have hn' : 0 < n := (pow_pos (by decide : 0 < (3 : ℕ)) k).trans_le hn
    exact (Nat.le_log_iff_pow_le (by decide) hn'.ne').2 hn
  have powers := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2:ℝ)/3 < 1)).comp log_grows
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => by positivity))
    (g := fun n : ℕ => (3:ℝ) * (2/3)^(Nat.log 3 n))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    let k := Nat.log 3 n
    have hLo : 3^k ≤ n := Nat.pow_log_le_self 3 (by omega)
    have hHi : n ≤ 3^(k+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
    have hcount := (Finset.card_le_card (missing_mono (start n) hHi)).trans (missing_block (start n) k)
    have hLo' : (3:ℝ)^k ≤ n := by exact_mod_cast hLo
    have hcount' : ((missing (start n) n).card : ℝ) ≤ 3 * (2:ℝ)^k := by exact_mod_cast hcount
    calc ((missing (start n) n).card : ℝ) / n ≤ (3 * (2:ℝ)^k) / (3:ℝ)^k :=
            div_le_div₀ (by positivity) hcount' (by positivity) hLo'
         _ = 3 * (2/3)^k := by rw [div_pow]; ring
  · simpa only [Function.comp_apply, mul_zero] using powers.const_mul 3

#print axioms missing_block
#print axioms density_zero

end A064537Density
