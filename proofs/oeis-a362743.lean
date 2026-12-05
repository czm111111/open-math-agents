import OMAStatements.S_oeis_a362743

-- Original proof by @CubeJerry. Track the bound on the summands of each witness.
namespace A362743Interval

open OMA.S_oeis_a362743

private def Allowed (x : ℕ) : Prop := ∃ a b : ℕ, x = 4 ^ a + 5 ^ b

private def Covers (b u : ℕ) : Prop :=
  ∀ n, 19 ≤ n → n ≤ u →
    ∃ T : Finset ℕ, (∀ x ∈ T, Allowed x ∧ x ≤ b) ∧ ∑ x ∈ T, x = n

private theorem extend {b u x : ℕ} (h : Covers b u) (hbx : b < x)
    (hx : Allowed x) (hoverlap : 18 + x ≤ u) : Covers x (u + x) := by
  intro n hlo hhi
  by_cases hn : n ≤ u
  · obtain ⟨T, hT, hs⟩ := h n hlo hn
    exact ⟨T, fun y hy => ⟨(hT y hy).1, (hT y hy).2.trans hbx.le⟩, hs⟩
  obtain ⟨T, hT, hs⟩ := h (n - x) (by omega) (by omega)
  have hnmem : x ∉ T := fun hmem => hbx.not_ge (hT x hmem).2
  refine ⟨insert x T, ?_, by rw [Finset.sum_insert hnmem, hs]; omega⟩
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact ⟨hx, le_rfl⟩
  · exact ⟨(hT y hy).1, (hT y hy).2.trans hbx.le⟩

private def seedSet : Finset ℕ :=
  ((Finset.range 3).product (Finset.range 3)).image (fun p => 4 ^ p.1 + 5 ^ p.2)

private theorem seed_allowed (x : ℕ) (hx : x ∈ seedSet) : Allowed x := by
  obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨a, b, rfl⟩

set_option maxRecDepth 10000 in
private theorem seed : Covers 41 84 := by
  have covered : Finset.Icc 19 84 ⊆ seedSet.powerset.image (fun U => ∑ x ∈ U, x) := by
    decide +kernel
  have hb : ∀ x ∈ seedSet, x ≤ 41 := by decide
  intro n hlo hhi
  obtain ⟨T, hT, hs⟩ := Finset.mem_image.mp (covered (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))
  exact ⟨T, fun x hx => ⟨seed_allowed x (Finset.mem_powerset.mp hT hx),
    hb x (Finset.mem_powerset.mp hT hx)⟩, hs⟩

private theorem stages (n : ℕ) : Covers (4 ^ (n + 2) + 25) (4 ^ (n + 3) + 20) := by
  induction n with
  | zero => exact seed
  | succ n ih =>
    have hp : 16 ≤ 4 ^ (n + 2) := Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) (show 2 ≤ n + 2 by omega)
    have hq : 4 ^ (n + 3) = 4 ^ (n + 2) * 4 := pow_succ 4 (n + 2)
    have h₁ := extend ih (x := 4 ^ (n + 3) + 1) (by omega) ⟨n + 3, 0, rfl⟩ (by omega)
    have h₂ := extend h₁ (x := 4 ^ (n + 3) + 5) (by omega) ⟨n + 3, 1, rfl⟩ (by omega)
    have h₃ := extend h₂ (x := 4 ^ (n + 3) + 25) (by omega) ⟨n + 3, 2, rfl⟩ (by omega)
    intro m hmlo hmhi
    apply h₃ m hmlo
    change m ≤ 4 ^ (n + 4) + 20 at hmhi
    rw [pow_succ 4 (n + 3)] at hmhi
    omega

private theorem covers_all (m : ℕ) (hm : 19 ≤ m) : IsRepresentable m := by
  have hp := Nat.lt_pow_self (n := m + 3) (by decide : 1 < (4 : ℕ))
  obtain ⟨T, hT, hs⟩ := stages m m hm (by omega)
  exact ⟨T, fun x hx => (hT x hx).1, hs⟩

def exceptions : Finset ℕ := {1, 3, 4, 10, 12, 18}
def smallValues : Finset ℕ := {2, 5, 6, 9, 17}

lemma small_allowed {x : ℕ} (hx : x ∈ smallValues) : ∃ a b : ℕ, x = 4^a + 5^b :=
  seed_allowed x ((show smallValues ⊆ seedSet by decide) hx)

lemma allowed_small {x : ℕ} (hx : x ≤ 18) (h : ∃ a b : ℕ, x = 4^a + 5^b) :
    x ∈ smallValues := by
  rcases h with ⟨a,b,rfl⟩
  have h4 : 4^a ≤ 18 := (Nat.le_add_right _ _).trans hx
  have h5 : 5^b ≤ 18 := (Nat.le_add_left _ _).trans hx
  have ha : a ≤ 2 := by
    by_contra h
    have hpow := Nat.pow_le_pow_right (by omega : 0 < (4:ℕ)) (by omega : 3 ≤ a)
    norm_num at hpow
    omega
  have hb : b ≤ 1 := by
    by_contra h
    have hpow := Nat.pow_le_pow_right (by omega : 0 < (5:ℕ)) (by omega : 2 ≤ b)
    norm_num at hpow
    omega
  interval_cases a <;> interval_cases b <;> norm_num [smallValues] at *

lemma small_nonrep (n : ℕ) (hn : n ∈ exceptions) : ¬ IsRepresentable n := by
  rintro ⟨S, hS, hsum⟩
  have hn18 : n ≤ 18 := by
    norm_num [exceptions] at hn
    omega
  have hsub : S ⊆ smallValues := by
    intro x hx
    apply allowed_small
    · have hle : x ≤ ∑ y ∈ S, y := Finset.single_le_sum (fun y hy => Nat.zero_le y) hx
      omega
    · exact hS x hx
  have hno : ∀ S ∈ smallValues.powerset, ∀ n ∈ exceptions, (∑ x ∈ S, x) ≠ n := by decide
  exact hno S (Finset.mem_powerset.mpr hsub) n hn hsum

lemma small_rep (n : ℕ) (hn : 0 < n) (hn18 : n ≤ 18) (hne : n ∉ exceptions) :
    IsRepresentable n := by
  have hyes : ∀ n ∈ Finset.Icc 1 18, n ∉ exceptions →
      ∃ S ∈ smallValues.powerset, (∑ x ∈ S, x) = n := by decide
  obtain ⟨S,hS,hs⟩ := hyes n (Finset.mem_Icc.mpr ⟨hn,hn18⟩) hne
  refine ⟨S,?_,hs⟩
  intro x hx
  exact small_allowed ((Finset.mem_powerset.mp hS) hx)

end A362743Interval

open OMA.S_oeis_a362743 A362743Interval in
theorem OMA.solution : type_of% @OMA.S_oeis_a362743.main := by
  ext n
  change (0 < n ∧ ¬ IsRepresentable n) ↔ _
  have h : (0 < n ∧ ¬ IsRepresentable n) ↔ n ∈ exceptions := by
    constructor
    · rintro ⟨hn, hnot⟩
      by_contra hne
      apply hnot
      by_cases hn18 : n ≤ 18
      · exact small_rep n hn hn18 hne
      · exact covers_all n (by omega)
    · intro hn
      refine ⟨?_, small_nonrep n hn⟩
      norm_num [exceptions] at hn
      omega
  simpa [exceptions] using h
