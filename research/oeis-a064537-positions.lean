import A064537Cover

/-!
# The first stopping value gives the exact inverse position in A064537

The scalar and the block transitions are RoaringRagnar's reduction and the
project's merged proof `proofs/oeis-a064537.R1.H1.lean`. Compile that proof
as `A064537Cover` using the commands in `research/oeis-a064537-density.lean`.
The reverse implication, the position formula and their consequences below
are the contribution of @czm111111.
-/

namespace A064537Positions

open OMA.S_oeis_a064537 OMA.R_oeis_a064537_R1 RacerSwap

/-- The first multiple of three visited by the orbit from `s` is `3*i`. -/
def FirstAt (s i : ℕ) : Prop :=
  ∃ j : ℕ, RacerSwap.next^[j] s = 3*i ∧ ∀ h < j, RacerSwap.next^[h] s % 3 ≠ 0

private lemma position_unique {s i i' : ℕ} (hi : FirstAt s i) (hi' : FirstAt s i') : i = i' := by
  obtain ⟨j, val, before⟩ := hi
  obtain ⟨j', val', before'⟩ := hi'
  have eq : j = j' := by
    rcases lt_trichotomy j j' with lt | eq | gt
    · have h := before' j lt
      rw [val] at h
      omega
    · exact eq
    · have h := before j' gt
      rw [val'] at h
      omega
  subst j'
  omega

private lemma first_prepend {s i : ℕ} (hn : s % 3 ≠ 0) (h : FirstAt (RacerSwap.next s) i) :
    FirstAt s i := by
  obtain ⟨j, hit, before⟩ := h
  refine ⟨j+1, ?_, ?_⟩
  · simpa only [Function.iterate_succ_apply] using hit
  · intro l hl
    cases l with
    | zero => exact hn
    | succ l => simpa only [Function.iterate_succ_apply] using before l (by omega)

private lemma limit_injective : Function.Injective a := by
  intro i j h
  apply row_injective (max i j)
  rwa [stabilized _ _ (le_max_left i j), stabilized _ _ (le_max_right i j)]

/-- A label that is already known to occur gives a finite stopping witness.
For a fixed final index `i`, the row of the tracked state strictly advances. -/
theorem first_of_position (i k d : ℕ) (hk : 4 ≤ k) (hd : 0 < d) (hu : d ≤ k)
    (hi : a i = label k d) : FirstAt (3*k+2*d) i := by
  by_cases behind : i < k
  · have same : B (k-1) i = B (k-1) (k+d) := (stabilized _ _ (by omega)).trans hi
    have he := row_injective (k-1) same
    omega
  by_cases boundaryStep : d ≤ 2
  · have hn : (3*k+2*d)%3 ≠ 0 := by omega
    have step : RacerSwap.next (3*k+2*d) = 3*(k+3)+2*(k+d-4) := by
      unfold RacerSwap.next
      split_ifs <;> omega
    apply first_prepend hn
    rw [step]
    exact first_of_position i (k+3) (k+d-4) (by omega) (by omega) (by omega)
      (hi.trans (boundary k d hk hd boundaryStep).symm)
  by_cases terminal : d = 3
  · subst d
    have last : a (k+2) = label k 3 := (fixed k).trans (ordinary k 3 hk (by decide) hu)
    have idx : i = k+2 := limit_injective (hi.trans last.symm)
    exact ⟨0, by change 3*k+2*3=3*i; omega, by simp⟩
  · have hs : 3*(k+2)+2*(d-3) = 3*k+2*d := by omega
    rw [← hs]
    exact first_of_position i (k+2) (d-3) (by omega) (by omega) (by omega)
      (hi.trans (ordinary k d hk (by omega) hu).symm)
termination_by i+1-k
decreasing_by all_goals omega

theorem position_iff (i k d : ℕ) (hk : 4 ≤ k) (hd : 0 < d) (hu : d ≤ k) :
    a i = label k d ↔ FirstAt (3*k+2*d) i := by
  refine ⟨first_of_position i k d hk hd hu, fun h => ?_⟩
  obtain ⟨j, val, before⟩ := h
  have divisible : RacerSwap.next^[j] (3*k+2*d) % 3 = 0 := by rw [val]; omega
  obtain ⟨i', _, hi'⟩ := reach j k d hk hd hu divisible
  have eq := position_unique ⟨j, val, before⟩ (first_of_position i' k d hk hd hu hi')
  rwa [eq]

private lemma scalar_state {s : ℕ} (hs : 18 ≤ s) :
    ∃ k d : ℕ, 4 ≤ k ∧ 0 < d ∧ d ≤ k ∧ 3*k+2*d = s := by
  let d := 3-s%3
  refine ⟨(s-2*d)/3, d, ?_, ?_, ?_, ?_⟩ <;> dsimp [d] <;> omega

private lemma small_stops (s : ℕ) (hs : s < 18) : ∃ j : ℕ, RacerSwap.next^[j] s % 3 = 0 := by
  have finite_check : ∀ b : Fin 18, ∃ j : Fin 6, RacerSwap.next^[j.val] b.val % 3 = 0 := by decide
  obtain ⟨j, hj⟩ := finite_check ⟨s, hs⟩
  exact ⟨j.val, hj⟩

/-- With the merged R1.H1, universal arithmetic stopping is both necessary
and sufficient for the full, original block-swap permutation conjecture. -/
theorem original_iff_stopping : Set.BijOn a {n : ℕ | 0 < n} {n : ℕ | 0 < n} ↔ H2 := by
  refine ⟨fun h s _ => ?_, OMA.R_oeis_a064537_R1.main OMA.solution⟩
  change ∃ j : ℕ, RacerSwap.next^[j] s % 3 = 0
  by_cases small : s < 18
  · exact small_stops s small
  obtain ⟨k, d, hk, hd, hu, val⟩ := scalar_state (by omega : 18 ≤ s)
  have pos : 0 < label k d := row_positive _ _ (by omega)
  obtain ⟨i, _, hi⟩ := h.surjOn pos
  obtain ⟨j, hit, _⟩ := first_of_position i k d hk hd hu hi
  exact ⟨j, by rw [← val, hit]; omega⟩

/-- It suffices to prove stopping for the three residue classes with no
predecessor under a nonstopping step. All other cases descend strictly. -/
theorem stopping_iff_roots : H2 ↔
    ∀ s : ℕ, 0 < s → (s%5=1 ∨ s%5=2 ∨ s%5=4) → ∃ j : ℕ, RacerSwap.next^[j] s % 3 = 0 := by
  refine ⟨fun h s hs _ => h s hs, fun roots s => ?_⟩
  change 0 < s → ∃ j : ℕ, RacerSwap.next^[j] s % 3 = 0
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    by_cases small : s < 18
    · exact small_stops s small
    by_cases root : s%5=1 ∨ s%5=2 ∨ s%5=4
    · exact roots s hs root
    have back : ∃ y : ℕ, 0 < y ∧ y < s ∧ y%3 ≠ 0 ∧ RacerSwap.next y = s := by
      by_cases r : s%5=0
      · refine ⟨3*(s/5)+1, by omega, by omega, by omega, ?_⟩
        unfold RacerSwap.next; split <;> omega
      · refine ⟨3*(s/5)+2, by omega, by omega, by omega, ?_⟩
        unfold RacerSwap.next; split <;> omega
    obtain ⟨y,hy,lt,nonzero,step⟩ := back
    obtain ⟨j,hit⟩ := ih y lt hy
    cases j with
    | zero => exact False.elim (nonzero hit)
    | succ j => exact ⟨j, by simpa only [Function.iterate_succ_apply,step] using hit⟩

/-- The scalar belonging to an original label at its first left-block state. -/
def initialScalar (n : ℕ) : ℕ :=
  let s := (n+2)/3
  3*(s+1)+2*(n-2*s-1)

/-- For every original label starting at 12, the stopping orbit computes
its exact position, or else the label is absent. -/
theorem inverse_label {n : ℕ} (hn : 12 ≤ n) (i : ℕ) : a i = n ↔ FirstAt (initialScalar n) i := by
  let s := (n+2)/3
  let d := n-2*s-1
  have hs : 4 ≤ s := by dsimp [s]; omega
  have prev : 3*(s-1) < n := by dsimp [s]; omega
  have hd : 0 < d := by dsimp [d,s]; omega
  have hu : d ≤ s+1 := by dsimp [d,s]; omega
  have swap : P s (s+1+d) = n := by unfold P; dsimp [d,s]; split_ifs <;> omega
  have prevrow : B s (s+1+d) = B (s-1) (P s (s+1+d)) := by
    conv_lhs => rw [← show s-1+1=s by omega]; unfold B
    simp only [show s-1+1=s by omega]
  rw [swap, untouched _ _ prev] at prevrow
  have lab : label (s+1) d = n := by simpa [label] using prevrow
  change a i = n ↔ FirstAt (3*(s+1)+2*d) i
  simpa only [lab] using position_iff i (s+1) d (by omega) hd hu

/-- This certificate uses 21 scalar steps even though its index exceeds 19 million. -/
theorem position_of_753 : a 19074671 = 753 := by
  apply (inverse_label (by decide : 12 ≤ 753) _).2
  exact ⟨21, by decide, by decide⟩

/-- For this input family each of the first `t` scalar branches has residue one. -/
private theorem ones_run (t s w : ℕ) (hs : 2*s = 5+3^t*w) :
    good t s ∧ 2*RacerSwap.next^[t] s = 5+5^t*w := by
  induction t generalizing s w with
  | zero => exact ⟨by simp [good], by simpa using hs⟩
  | succ t ih =>
    rw [pow_succ', Nat.mul_assoc] at hs
    have mod1 : s%3=1 := by omega
    have step : 2*RacerSwap.next s = 5+3^t*(5*w) := by
      rw [show 3^t*(5*w)=5*(3^t*w) by ring]
      simp only [RacerSwap.next, mod1, if_true]
      omega
    obtain ⟨before, last⟩ := ih _ _ step
    constructor
    · intro j hj
      cases j with
      | zero => simpa using (show s % 3 ≠ 0 by omega)
      | succ j => simpa only [Function.iterate_succ_apply] using before j (by omega)
    · rw [Function.iterate_succ_apply, last, pow_succ]
      ring

/-- Put j = 4*t + 6. The label 3*((3^j+1)/10)+1 occurs at (5^j+5)/6,
and the first multiple of three is reached after precisely j scalar steps. -/
theorem long_returns (t : ℕ) :
    let j := 4*t+6
    let n := 3*((3^j+1)/10)+1
    let i := (5^j+5)/6
    a i = n ∧ good j (initialScalar n) ∧ RacerSwap.next^[j] (initialScalar n) = 3*i := by
  let j := 4*t+6
  let q := (3^j+1)/10
  let n := 3*q+1
  let i := (5^j+5)/6
  change a i = n ∧ good j (initialScalar n) ∧ RacerSwap.next^[j] (initialScalar n) = 3*i
  have exp3 : (3:ℕ)^j = 81^t*729 := by dsimp [j]; rw [pow_add,pow_mul]; norm_num
  have exp5 : (5:ℕ)^j = 625^t*15625 := by dsimp [j]; rw [pow_add,pow_mul]; norm_num
  have mod3 : 3^j ≡ 9 [MOD 10] := by
    rw [exp3]
    simpa using ((by decide : 81 ≡ 1 [MOD 10]).pow t).mul (by decide : 729 ≡ 9 [MOD 10])
  have six : 5^j ≡ 1 [MOD 6] := by
    rw [exp5]
    simpa using ((by decide : 625 ≡ 1 [MOD 6]).pow t).mul (by decide : 15625 ≡ 1 [MOD 6])
  change 3^j % 10 = 9 at mod3
  change 5^j % 6 = 1 at six
  have hq : 10*q = 3^j+1 := by dsimp [q]; omega
  have hi : 6*i = 5^j+5 := by dsimp [i]; omega
  have powpos : 0 < (81:ℕ)^t := by positivity
  have qlarge : 4 ≤ q := by omega
  have lab : initialScalar n = 5*q+2 := by dsimp [initialScalar,n]; omega
  have e : 2*initialScalar n = 5+3^j*1 := by rw [lab]; omega
  obtain ⟨before,last⟩ := ones_run j (initialScalar n) 1 e
  have val : RacerSwap.next^[j] (initialScalar n) = 3*i := by omega
  have hn : 12 ≤ n := by dsimp [n]; omega
  exact ⟨(inverse_label hn i).2 ⟨j,val,before⟩,before,val⟩

/-- Agreement of the first `t` residues determines the starting value modulo `3^t`. -/
private lemma prefix_congruence (t x y : ℕ)
    (eqs : ∀ j < t, RacerSwap.next^[j] x % 3 = RacerSwap.next^[j] y % 3) :
    x ≡ y [MOD 3^t] := by
  induction t generalizing x y with
  | zero => change x%1 = y%1; omega
  | succ t ih =>
    have hr : x%3 = y%3 := eqs 0 (by omega)
    have step := ih (RacerSwap.next x) (RacerSwap.next y) (fun j hj => by
      simpa only [Function.iterate_succ_apply] using eqs (j+1) (by omega))
    have sameQuot : x/3 ≡ y/3 [MOD 3^t] := by
      have hc : (3^t).Coprime 5 := (by decide : (3:ℕ).Coprime 5).pow_left t
      apply Nat.ModEq.cancel_left_of_coprime hc
      unfold RacerSwap.next at step
      rw [hr] at step
      split at step
      · exact step
      · exact Nat.ModEq.add_right_cancel' 3 step
    calc x = x%3+3*(x/3) := (Nat.mod_add_div x 3).symm
         _ ≡ x%3+3*(y/3) [MOD 3^(t+1)] := by
           simpa only [pow_succ'] using (sameQuot.mul_left' 3).add_left (x%3)
         _ = y := by rw [hr, Nat.mod_add_div]

private lemma word_identifies {x y : ℕ}
    (h : ∀ j, RacerSwap.next^[j] x % 3 = RacerSwap.next^[j] y % 3) : x=y := by
  let t := max x y + 1
  have big : t < (3:ℕ)^t := Nat.lt_pow_self (by decide)
  have hx : x < 3^t := lt_trans (by dsimp [t]; omega) big
  have hy : y < 3^t := lt_trans (by dsimp [t]; omega) big
  have eq := prefix_congruence t x y (fun j _ => h j)
  change x%3^t = y%3^t at eq
  simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using eq

/-- No two distinct tails of the residue word of a scalar orbit starting at
four or above can agree. Any infinite survivor would need an aperiodic word. -/
theorem unequal_tails {s u v : ℕ} (hs : 4 ≤ s) (huv : u < v) :
    ∃ j : ℕ, RacerSwap.next^[j+u] s % 3 ≠ RacerSwap.next^[j+v] s % 3 := by
  have grows (x : ℕ) (hx : 4 ≤ x) : x < RacerSwap.next x := by
    unfold RacerSwap.next
    split <;> omega
  have large (k : ℕ) : 4 ≤ RacerSwap.next^[k] s := by
    induction k with
    | zero => exact hs
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans ((grows _ ih).le)
  have mono : StrictMono (fun k : ℕ => RacerSwap.next^[k] s) := by
    apply strictMono_nat_of_lt_succ
    intro k
    simpa only [Function.iterate_succ_apply'] using grows _ (large k)
  by_contra! eqs
  have same : RacerSwap.next^[u] s = RacerSwap.next^[v] s :=
    word_identifies (fun j => by simpa only [Function.iterate_add_apply] using eqs j)
  exact (mono huv).ne same

private lemma crosses_two_to_one {s : ℕ} (hs : 4 ≤ s)
    (never : ∀ j : ℕ, RacerSwap.next^[j] s % 3 ≠ 0) :
    ∃ k : ℕ, RacerSwap.next^[k] s % 3 = 2 ∧ RacerSwap.next^[k+1] s % 3 = 1 := by
  by_contra! excluded
  have stays (k : ℕ) (h : RacerSwap.next^[k] s % 3 = 2) (j : ℕ) :
      RacerSwap.next^[j+k] s % 3 = 2 := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Nat.succ_add]
      change RacerSwap.next^[j+k+1] s % 3 = 2
      have h1 := excluded (j+k) ih
      have h0 := never (j+k+1)
      omega
  by_cases anyTwo : ∃ k : ℕ, RacerSwap.next^[k] s % 3 = 2
  · obtain ⟨k,hk⟩ := anyTwo
    obtain ⟨j,diff⟩ := unequal_tails (s:=s) (u:=k) (v:=k+1) hs (by omega)
    have left := stays k hk j
    have right := stays k hk (j+1)
    rw [show j+1+k=j+(k+1) by omega] at right
    exact diff (left.trans right.symm)
  · push Not at anyTwo
    obtain ⟨j,diff⟩ := unequal_tails (s:=s) (u:=0) (v:=1) hs (by decide)
    have h0 := never (j+0)
    have h1 := never (j+1)
    have h2 := anyTwo (j+0)
    have h3 := anyTwo (j+1)
    omega

private def digit (s : ℕ) : ℤ := if s%3 = 1 then 5 else 1

private lemma digit_cases (s : ℕ) : digit s = 1 ∨ digit s = 5 := by
  unfold digit; split <;> simp

private lemma digit_step (s : ℕ) (h : s%3 ≠ 0) :
    3*(RacerSwap.next s : ℤ) = 5*(s : ℤ)-digit s := by
  unfold RacerSwap.next digit
  split <;> push_cast <;> omega

/-- Difference between a putative survivor and twice a proposed smaller one. -/
def gap (s m j : ℕ) : ℤ := (RacerSwap.next^[j] s : ℤ)-2*(RacerSwap.next^[j] m : ℤ)

private lemma gap_bounds (c : ℕ → ℤ) (lo hi : ℤ) (bound : ∀ k, lo ≤ c k ∧ c k ≤ hi)
    (step : ∀ k, 5*c k-3 ≤ 3*c (k+1) ∧ 3*c (k+1) ≤ 5*c k+9) :
    ∀ k, -4 ≤ c k ∧ c k ≤ 1 := by
  have above (k : ℕ) (hk : 2 ≤ c k) (t : ℕ) : c k + t ≤ c (k+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := (step (k+t)).1
      change c k + (Nat.succ t : ℤ) ≤ c (k+t+1)
      rw [Nat.cast_succ]
      omega
  have below (k : ℕ) (hk : c k ≤ -5) (t : ℕ) : c (k+t) ≤ c k - t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := (step (k+t)).2
      change c (k+t+1) ≤ c k - (Nat.succ t : ℤ)
      rw [Nat.cast_succ]
      omega
  intro k
  constructor
  · by_contra! low
    have h := below k (by omega) (c k-lo+1).toNat
    have h' := (bound (k+(c k-lo+1).toNat)).1
    omega
  · by_contra! high
    have h := above k (by omega) (hi-c k+1).toNat
    have h' := (bound (k+(hi-c k+1).toNat)).2
    omega

/-- An infinite descent that halves a survivor while keeping both scalar orbits
within a bounded additive error cannot work for any positive surviving start. -/
theorem no_bounded_halving {s m : ℕ} (hs : 4 ≤ s)
    (neverS : ∀ j : ℕ, RacerSwap.next^[j] s % 3 ≠ 0)
    (neverM : ∀ j : ℕ, RacerSwap.next^[j] m % 3 ≠ 0) :
    ¬ ∃ lo hi : ℤ, ∀ j, lo ≤ gap s m j ∧ gap s m j ≤ hi := by
  rintro ⟨lo,hi,bounds⟩
  have step (j : ℕ) : 3*gap s m (j+1) =
      5*gap s m j + 2*digit (RacerSwap.next^[j] m) - digit (RacerSwap.next^[j] s) := by
    have x := digit_step _ (neverS j)
    have y := digit_step _ (neverM j)
    simp only [gap, Function.iterate_succ_apply']
    omega
  have box := gap_bounds (gap s m) lo hi bounds (fun j => by
    rw [step j]
    have x := digit_cases (RacerSwap.next^[j] s)
    have y := digit_cases (RacerSwap.next^[j] m)
    omega)
  obtain ⟨k,initial,following⟩ := crosses_two_to_one hs neverS
  have fst := step k
  have snd := step (k+1)
  have digit0 : digit (RacerSwap.next^[k] s) = 1 := if_neg (by omega)
  have digit1 : digit (RacerSwap.next^[k+1] s) = 5 := if_pos following
  rw [digit0] at fst
  rw [digit1] at snd
  have d0 := digit_cases (RacerSwap.next^[k] m)
  have d1 := digit_cases (RacerSwap.next^[k+1] m)
  have b0 := box k
  have b1 := box (k+1)
  have b2 := box (k+1+1)
  omega

#print axioms position_iff
#print axioms original_iff_stopping
#print axioms stopping_iff_roots
#print axioms inverse_label
#print axioms position_of_753
#print axioms long_returns
#print axioms unequal_tails
#print axioms no_bounded_halving

end A064537Positions
