import Mathlib

/-!
# Eventually quasi-polynomial continued fractions in OEIS A080054

Peter Bala's conjecture (2019) concerns each fixed positive-index
partial denominator of the simple continued fraction of F(1/m).
Here F is evaluated by the triangular-number theta quotient
listed in the entry. The integer part has index zero.
-/

namespace A080054

open Filter Finset
open scoped Topology

def triangular : ℕ → ℕ
  | 0 => 0
  | k + 1 => triangular k + k + 1

def weight (signed : Bool) (j : ℕ) : ℚ :=
  if ∃ i ∈ Finset.range (j + 1), triangular i = j then
    if signed then (-1) ^ j else 1
  else 0

noncomputable def theta (signed : Bool) (n : ℕ) : ℝ :=
  ∑' j : ℕ, (weight signed j : ℝ) * (1 / (n : ℝ)) ^ j

noncomputable def value (n : ℕ) : ℝ := theta false n / theta true n

noncomputable def complete (x : ℝ) : ℕ → Option ℝ
  | 0 => some x
  | i + 1 => (complete x i).bind fun y =>
      if Int.fract y = 0 then none else some (Int.fract y)⁻¹

def EventualQP (f : ℕ → Option ℤ) : Prop :=
  ∃ (D : ℕ) (hD : 0 < D) (P : Fin D → Polynomial ℚ) (N : ℕ),
    ∀ n : ℕ, N ≤ n → ∃ z : ℤ, f n = some z ∧
      (z : ℚ) = (P ⟨n % D, Nat.mod_lt _ hD⟩).eval (n : ℚ)

end A080054



/-!
The asymptotic continued-fraction machinery adapts @rleshner's
A098151 proof in lefttosolve2/open-math-agents, PR #75467 (Apache-2.0),
including the rational polynomial period and one-sided floor lemmas
adapted there from A247112 (PR #54883).

The support computation and independence of the unsigned and signed
triangular-number series are specific to A080054.
-/


namespace A080054Period
open Polynomial Filter

-- The period and one-sided floor lemmas are from the A247112 proof in PR #54883.
lemma power_jump (D t r i : ℕ) : ∃ a : ℤ,
    ((D*t+r:ℕ):ℤ)^i=(r:ℤ)^i+(D:ℤ)*a := by
  induction i with
  | zero => exact ⟨0,by simp⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(t:ℤ)*(r:ℤ)^i+k*((D*t+r:ℕ):ℤ),?_⟩
    rw [pow_succ,pow_succ,hk]; push_cast; ring

lemma period (P : Polynomial ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ r t : ℕ, ∃ z : ℤ,
    P.eval ((D*t+r:ℕ):ℚ)=P.eval (r:ℚ)+(z:ℚ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D,hD,p1⟩ := hp; obtain ⟨K,hK,q1⟩ := hq
    refine ⟨D*K,by positivity,?_⟩; intro r t
    obtain ⟨v,hv⟩ := p1 r (K*t); obtain ⟨w,hw⟩ := q1 r (D*t)
    rw [←Nat.mul_assoc] at hv; rw [←Nat.mul_assoc,Nat.mul_comm K D] at hw
    exact ⟨v+w,by rw [eval_add,eval_add,hv,hw]; push_cast;ring⟩
  | monomial i c =>
    refine ⟨c.den,c.den_pos,?_⟩; intro r t
    obtain ⟨z,hz⟩ := power_jump c.den t r i
    have hq : ((c.den*t+r:ℕ):ℚ)^i = (r:ℚ)^i+(c.den:ℚ)*(z:ℚ) := by exact_mod_cast hz
    refine ⟨c.num*z,?_⟩
    rw [eval_monomial,eval_monomial,hq]
    push_cast
    have hh : (c.num:ℚ)/(c.den:ℚ)=c := c.num_div_den
    have hc : c*(c.den:ℚ) = (c.num:ℚ) := ((eq_div_iff (by exact_mod_cast c.den_nz : (c.den:ℚ)≠0)).mp hh.symm)
    linear_combination (z:ℚ)*hc

lemma floor_side (q : ℚ) (e : ℕ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hs : (∀ᶠ n in atTop, 0 < e n) ∨ (∀ᶠ n in atTop, e n < 0)) :
    ∃ z : ℤ, 0 ≤ q-(z:ℚ) ∧ q-(z:ℚ) ≤ 1 ∧ ∀ᶠ n in atTop, ⌊(q:ℝ)+e n⌋ = z := by
  rcases hs with hp|hm
  · let z := ⌊q⌋
    have h1 : (z:ℚ) ≤ q := Int.floor_le _
    have h2 : q < (z:ℚ)+1 := Int.lt_floor_add_one _
    refine ⟨z,by linarith,by linarith,?_⟩
    have hr1 : (z:ℝ) ≤ (q:ℝ) := by exact_mod_cast h1
    have hr2 : (q:ℝ) < (z:ℝ)+1 := by exact_mod_cast h2
    filter_upwards [hp,he.eventually_lt_const (by linarith : 0 < (z:ℝ)+1-(q:ℝ))] with n hp hsmall
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  · let z := ⌈q⌉-1
    have h1 : (z:ℚ) < q := by dsimp [z]; push_cast; linarith [Int.ceil_lt_add_one q]
    have h2 : q ≤ (z:ℚ)+1 := by dsimp [z]; push_cast; simpa using Int.le_ceil q
    refine ⟨z,by linarith,by linarith,?_⟩
    have hr1 : (z:ℝ) < (q:ℝ) := by exact_mod_cast h1
    have hr2 : (q:ℝ) ≤ (z:ℝ)+1 := by exact_mod_cast h2
    filter_upwards [hm,he.eventually_const_lt (by linarith : (z:ℝ)-(q:ℝ)<0)] with n hm hsmall
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩


theorem fract_period (P : Polynomial ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ i j : ℕ,
    i % D = j % D → Int.fract (P.eval (i:ℚ)) = Int.fract (P.eval (j:ℚ)) := by
  obtain ⟨D,hD,h⟩ := period P
  refine ⟨D,hD,?_⟩
  have reduce (i : ℕ) : Int.fract (P.eval (i:ℚ)) = Int.fract (P.eval ((i % D:ℕ):ℚ)) := by
    obtain ⟨z,hz⟩ := h (i%D) (i/D)
    rw [Nat.div_add_mod] at hz
    rw [hz,Int.fract_add_intCast]
  intro i j hij
  rw [reduce i,reduce j,hij]
end A080054Period

namespace A080054
open Filter Finset
abbrev Seq := ℕ → ℝ
def Bounded (a:ℕ→ℚ) := ∃ C:ℝ, 0≤C ∧ ∀ j, |(a j:ℝ)|≤C
noncomputable def ev (a:ℕ→ℚ) (n:ℕ) : ℝ := ∑' j:ℕ, (a j:ℝ)*(1/(n:ℝ))^j
noncomputable def val (p:Polynomial ℚ) (x:ℚ) : ℝ := (p.eval x:ℚ)



lemma weight_bound (s : Bool) : Bounded (weight s) := by
  refine ⟨1, by norm_num, fun j => ?_⟩
  unfold weight
  split_ifs <;> simp [abs_pow]


lemma summ {a:ℕ→ℚ} (h:Bounded a) {n:ℕ} (hn:2≤n) :
    Summable (fun j:ℕ=>(a j:ℝ)*(1/(n:ℝ))^j) := by
  obtain ⟨C,hC,ha⟩:=h
  have hx : |1/(n:ℝ)|<1 := by rw [abs_of_nonneg (by positivity)];exact (div_lt_one (by positivity)).2 (by exact_mod_cast (show 1<n by omega))
  apply Summable.of_norm_bounded ((summable_geometric_of_abs_lt_one hx).mul_left C)
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(1/(n:ℝ))^j)]
  exact mul_le_mul_of_nonneg_right (ha j) (by positivity)

lemma ev_add {a b:ℕ→ℚ} (ha:Bounded a) (hb:Bounded b) {n:ℕ} (hn:2≤n) :
    ev (fun j=>a j+b j) n=ev a n+ev b n := by
  unfold ev
  rw [←(summ ha hn).tsum_add (summ hb hn)]
  apply tsum_congr
  intro j;push_cast;ring

def shift (i:ℕ) (a:ℕ→ℚ) (j:ℕ) := if i≤j then a (j-i) else 0
noncomputable def polyMix (p:Polynomial ℚ) (a:ℕ→ℚ) (j:ℕ) : ℚ :=
  ∑ i ∈ p.support, p.coeff i*shift i a j

lemma shiftBound {a:ℕ→ℚ} {C:ℝ} (hc:0≤C) (ha:∀ j,|(a j:ℝ)|≤C) (i j:ℕ) :
    |(shift i a j:ℝ)|≤C := by unfold shift;split_ifs <;> simp_all

lemma polyBound {a:ℕ→ℚ} (h:Bounded a) (p:Polynomial ℚ) : Bounded (polyMix p a) := by
  obtain ⟨C,hC,ha⟩:=h
  refine ⟨∑ i ∈ p.support, |(p.coeff i:ℝ)| *C,by positivity,fun j=>?_⟩
  unfold polyMix
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (shiftBound hC ha i j) (abs_nonneg _)

lemma shiftSum {a:ℕ→ℚ} (h:Bounded a) (i:ℕ) {n:ℕ} (hn:2≤n) :
    HasSum (fun j:ℕ=>(shift i a j:ℝ)*(1/(n:ℝ))^j) ((1/(n:ℝ))^i*ev a n) := by
  rw [←hasSum_nat_add_iff' i]
  have e : (∑ j ∈ range i,(shift i a j:ℝ)*(1/(n:ℝ))^j)=0 := by
    apply sum_eq_zero;intro j hj
    simp [shift,not_le.mpr (mem_range.mp hj)]
  rw [e,sub_zero]
  have e' : (fun j:ℕ=>(shift i a (j+i):ℝ)*(1/(n:ℝ))^(j+i)) =
      (fun j:ℕ=>(1/(n:ℝ))^i*((a j:ℝ)*(1/(n:ℝ))^j)) := by
    funext j;simp [shift,pow_add];ring
  rw [e']
  exact (summ h hn).hasSum.mul_left _

lemma polyEval {a:ℕ→ℚ} (h:Bounded a) (p:Polynomial ℚ) {n:ℕ} (hn:2≤n) :
    ev (polyMix p a) n=val p (1/n)*ev a n := by
  have s (i:ℕ) (_:i∈p.support) := (shiftSum h i hn).mul_left (p.coeff i:ℝ)
  have e:=hasSum_sum s
  have v : val p (1/n)*ev a n = ∑ i ∈ p.support,(p.coeff i:ℝ)*((1/(n:ℝ))^i*ev a n) := by
    rw [val,Polynomial.eval_eq_sum,Polynomial.sum]
    push_cast
    rw [Finset.sum_mul]
    apply sum_congr rfl;intro i _;ring
  rw [v,←e.tsum_eq]
  apply tsum_congr
  intro j
  unfold polyMix
  push_cast
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro i _;ring

lemma addBound {a b:ℕ→ℚ} (ha:Bounded a) (hb:Bounded b) : Bounded (fun j=>a j+b j) := by
  obtain ⟨C,hC,h⟩:=ha;obtain ⟨D,hD,g⟩:=hb
  exact ⟨C+D,add_nonneg hC hD,fun j=>by push_cast;exact (abs_add_le _ _).trans (add_le_add (h j) (g j))⟩

lemma evTail {a:ℕ→ℚ} {C:ℝ} (hc:0≤C) (hb:∀ j, |(a j:ℝ)|≤C) {n:ℕ} (hn:2≤n) :
    |ev a n|≤2*C := by
  have h:=summ (a:=a) ⟨C,hc,hb⟩ hn
  have nr : (2:ℝ)≤n := by exact_mod_cast hn
  have hx : 0≤1/(n:ℝ) := by positivity
  have hy : 1/(n:ℝ)≤1/2 := by gcongr
  have hs:=summable_geometric_of_abs_lt_one (show |1/(n:ℝ)|<1 by rw [abs_of_nonneg hx];linarith)
  calc |ev a n| = ‖∑'j,(a j:ℝ)*(1/(n:ℝ))^j‖ := (Real.norm_eq_abs _).symm
       _ ≤ ∑' j, ‖(a j:ℝ)*(1/(n:ℝ))^j‖ := norm_tsum_le_tsum_norm h.norm
       _ ≤ ∑' j, C*(1/(n:ℝ))^j := h.norm.tsum_le_tsum (fun j=>by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx j)]
          exact mul_le_mul_of_nonneg_right (hb j) (pow_nonneg hx j)) (hs.mul_left C)
       _ = C*(1-1/(n:ℝ))⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hx (by linarith)]
       _ ≤ 2*C := by
         rw [←div_eq_mul_inv]
         apply (div_le_iff₀ (by linarith)).2
         nlinarith [mul_nonneg hc (sub_nonneg.mpr hy)]

lemma leading {a:ℕ→ℚ} (hb:Bounded a) (k:ℕ) (hz:∀ j<k,a j=0) :
    Tendsto (fun n:ℕ=>ev a n*(n:ℝ)^k) atTop (nhds (a k:ℝ)) := by
  obtain ⟨C,hC,ha⟩:=hb
  have hlim : Tendsto (fun n:ℕ=>2*C/(n:ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  have pos:0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let b:=fun j:ℕ=>a (j+(k+1))
  have he:= (summ (a:=a) ⟨C,hC,ha⟩ hn).sum_add_tsum_nat_add (k+1)
  have pre : (∑j ∈ range (k+1),(a j:ℝ)*(1/(n:ℝ))^j)=(a k:ℝ)*(1/(n:ℝ))^k := by
    rw [sum_range_succ]
    rw [show (∑j ∈ range k,(a j:ℝ)*(1/(n:ℝ))^j)=0 by
      apply sum_eq_zero;intro j hj;simp [hz j (mem_range.mp hj)],zero_add]
  have rem : (∑'j:ℕ,(a (j+(k+1)):ℝ)*(1/(n:ℝ))^(j+(k+1))) =
      ev b n*(1/(n:ℝ))^(k+1) := by
    rw [ev,←tsum_mul_right]
    apply tsum_congr;intro j;rw [pow_add];ring
  rw [pre,rem] at he
  have eq : ev a n*(n:ℝ)^k-(a k:ℝ)=ev b n/n := by
    change _=ev a n at he
    rw [←he,pow_succ,div_pow,one_pow]
    field_simp;ring
  rw [eq,Real.norm_eq_abs,abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right (evTail hC (fun j=>ha (j+(k+1))) hn) pos.le
end A080054

namespace A080054

open Polynomial Finset

lemma triangular_strictMono : StrictMono triangular :=
  strictMono_nat_of_lt_succ (fun i => by simp [triangular])

lemma index_le_triangular (i : ℕ) : i ≤ triangular i := by
  induction i with
  | zero => simp [triangular]
  | succ i ih => simp [triangular]

lemma weight_at (s : Bool) (i : ℕ) :
    weight s (triangular i) = if s then (-1) ^ triangular i else 1 := by
  unfold weight
  rw [if_pos ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le (index_le_triangular i)), rfl⟩]

lemma supported {s : Bool} {m : ℕ} (h : weight s m ≠ 0) :
    ∃ k, m = triangular k := by
  unfold weight at h
  split_ifs at h with he hs
  · obtain ⟨i, _, hi⟩ := he
    exact ⟨i, hi.symm⟩
  · obtain ⟨i, _, hi⟩ := he
    exact ⟨i, hi.symm⟩
  · contradiction

lemma triangular_unique {i u j k D : ℕ} (hi : i ≤ D) (hu : u ≤ D)
    (hj : D < j) (h : triangular j + i = triangular k + u) : j = k ∧ i = u := by
  have gap {a b : ℕ} (hab : a < b) :
      triangular a + (a + 1) ≤ triangular b := by
    simpa only [triangular, Nat.add_assoc] using
      triangular_strictMono.monotone (show a + 1 ≤ b by omega)
  rcases lt_trichotomy j k with lt | rfl | gt
  · have := gap lt
    omega
  · exact ⟨rfl, by omega⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have prev := gap (show k < j + 1 by omega)
    have hprev := triangular_strictMono.monotone (show k ≤ j by omega)
    rw [triangular] at h
    omega

lemma mix_at (p : Polynomial ℚ) (s : Bool) {i j D : ℕ}
    (hi : i ≤ D) (hp : p.natDegree ≤ D) (hj : D < j) :
    polyMix p (weight s) (triangular j + i) =
      p.coeff i * weight s (triangular j) := by
  unfold polyMix
  rw [Finset.sum_eq_single i]
  · rw [shift, if_pos (by omega), Nat.add_sub_cancel]
  · intro u hu hne
    have hdeg := (le_natDegree_of_mem_supp u hu).trans hp
    have hzero : shift u (weight s) (triangular j + i) = 0 := by
      by_contra hnonzero
      unfold shift at hnonzero
      split_ifs at hnonzero with hle
      · obtain ⟨k, hk⟩ := supported hnonzero
        have hcollision : triangular j + i = triangular k + u := by omega
        exact hne (triangular_unique hi hdeg hj hcollision).2.symm
      · contradiction
    rw [hzero, mul_zero]
  · intro hi'
    simp [notMem_support_iff.mp hi']

lemma triangular_four (n : ℕ) :
    triangular (n + 4) = triangular n + 4 * n + 10 := by
  simp only [triangular]
  omega

lemma triangular_four_mul_mod (j : ℕ) : triangular (4 * j) % 2 = 0 := by
  induction j with
  | zero => simp [triangular]
  | succ j ih =>
    rw [Nat.mul_succ, triangular_four]
    omega

lemma independent (p q : Polynomial ℚ) (h : p ≠ 0 ∨ q ≠ 0) :
    ∃ k, polyMix p (weight false) k + polyMix q (weight true) k ≠ 0 := by
  by_contra! hz
  let D := max p.natDegree q.natDegree
  have dp : p.natDegree ≤ D := le_max_left _ _
  have dq : q.natDegree ≤ D := le_max_right _ _
  let j := 4 * (D + 1)
  have hj : D < j := by dsimp [j]; omega
  have he : Even (triangular j) := Nat.even_iff.mpr (triangular_four_mul_mod _)
  have ho : Odd (triangular (j + 1)) := by
    apply Nat.odd_iff.mpr
    have he' := Nat.even_iff.mp he
    rw [triangular]
    dsimp [j] at *
    omega
  have hc (i : ℕ) (hi : i ≤ D) : p.coeff i = 0 ∧ q.coeff i = 0 := by
    have e := hz (triangular j + i)
    have o := hz (triangular (j + 1) + i)
    rw [mix_at p false hi dp hj, mix_at q true hi dq hj, weight_at, weight_at] at e
    rw [mix_at p false hi dp (by omega), mix_at q true hi dq (by omega),
      weight_at, weight_at] at o
    simp [he.neg_one_pow] at e
    simp [ho.neg_one_pow] at o
    exact ⟨by linarith, by linarith⟩
  rcases h with hp | hq
  · exact (Polynomial.leadingCoeff_ne_zero.mpr hp) (hc p.natDegree dp).1
  · exact (Polynomial.leadingCoeff_ne_zero.mpr hq) (hc q.natDegree dq).2


end A080054


namespace A080054
open Filter Polynomial
noncomputable def line (p q:Polynomial ℚ) (n:ℕ) : ℝ := val p n*theta false n+val q n*theta true n
def Shape (f:Seq) (z:ℤ) (c:ℚ) := Tendsto (fun n:ℕ=>f n/(n:ℝ)^z) atTop (nhds (c:ℝ))
def HasLead (f:Seq) := ∃ z:ℤ, ∃ c:ℚ, c≠0 ∧ Shape f z c

lemma reflected (p:Polynomial ℚ) (D n:ℕ) (hd:p.natDegree≤D) (hn:0<n) :
    val (reflect D p) (1/n)*(n:ℝ)^D=val p n := by
  have nz:(n:ℚ)≠0 := by exact_mod_cast hn.ne'
  let _ : Invertible (n:ℚ):=invertibleOfNonzero nz
  have h:=eval₂_reflect_mul_pow (RingHom.id ℚ) (n:ℚ) D p hd
  simp only [invOf_eq_inv,eval₂_id] at h
  unfold val
  simpa only [one_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using congrArg ((↑):ℚ→ℝ) h

lemma line_lead (p q:Polynomial ℚ) (nz:p≠0 ∨ q≠0) : HasLead (line p q) := by
  let D:=max p.natDegree q.natDegree
  let P:=reflect D p
  let Q:=reflect D q
  have nz':P≠0 ∨ Q≠0 := by simpa [P,Q,reflect_eq_zero_iff] using nz
  let a:=fun j=>polyMix P (weight false) j + polyMix Q (weight true) j
  have h:∃ k,a k≠0:=independent P Q nz'
  let k:=Nat.find h
  have z:∀j<k,a j=0:=fun j hj=>not_ne_iff.mp (Nat.find_min h hj)
  have bound:=addBound (polyBound (weight_bound false) P) (polyBound (weight_bound true) Q)
  have v:=leading (a:=a) bound k z
  refine ⟨(D:ℤ)-k,a k,Nat.find_spec h,v.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have en:=ev_add (polyBound (weight_bound false) P) (polyBound (weight_bound true) Q) hn
  change ev a n=_ at en
  rw [polyEval (weight_bound false) P hn,polyEval (weight_bound true) Q hn] at en
  change ev a n=val P (1/n)*theta false n+val Q (1/n)*theta true n at en
  have r:=reflected p D n (le_max_left _ _) (by omega)
  have s:=reflected q D n (le_max_right _ _) (by omega)
  change val P _*_=val p _ at r
  change val Q _*_=val q _ at s
  have np:0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [line,en,←r,←s,zpow_sub₀ np.ne',zpow_natCast,zpow_natCast]
  field_simp

structure Mob where
  a : Polynomial ℚ
  b : Polynomial ℚ
  c : Polynomial ℚ
  d : Polynomial ℚ
  reg : a*d-b*c≠0

noncomputable def quotient (M:Mob) (n:ℕ) := line M.a M.b n/line M.c M.d n
noncomputable def lower (M:Mob) (P:Polynomial ℚ) : Mob :=
  ⟨M.a-P*M.c,M.b-P*M.d,M.c,M.d,by
    convert M.reg using 1
    ring⟩
noncomputable def swap (M:Mob) : Mob :=
  ⟨M.c,M.d,M.a,M.b,by
    intro e
    apply M.reg
    linear_combination -e⟩
noncomputable def start : Mob := ⟨1,0,0,1,by simp⟩

lemma shape_sign {f:Seq} {z:ℤ} {c:ℚ} (hc:c≠0) (h:Shape f z c) :
    (∀ᶠ n in atTop, 0<f n) ∨ (∀ᶠ n in atTop, f n<0) := by
  have nz : (c:ℝ)≠0 := by exact_mod_cast hc
  rcases lt_or_gt_of_ne nz with neg|pos
  · right
    filter_upwards [h.eventually_lt_const neg,eventually_ge_atTop 1] with n hn hp
    have := (div_lt_iff₀ (show 0<(n:ℝ)^z by positivity)).mp hn
    simpa using this
  · left
    filter_upwards [h.eventually_const_lt pos,eventually_ge_atTop 1] with n hn hp
    have := (lt_div_iff₀ (show 0<(n:ℝ)^z by positivity)).mp hn
    simpa using this

lemma shape_ne {f:Seq} (hf:HasLead f) : ∀ᶠ n in atTop,f n≠0 := by
  obtain ⟨z,c,hc,h⟩:=hf
  rcases shape_sign hc h with e|e
  · exact e.mono fun _ q=>q.ne'
  · exact e.mono fun _ q=>q.ne

lemma den_lead (M:Mob) : HasLead (line M.c M.d) := by
  apply line_lead
  by_contra! e
  exact M.reg (by simp [e.1,e.2])

lemma mob_lead (M:Mob) : HasLead (quotient M) := by
  have top: M.a≠0 ∨ M.b≠0 := by by_contra! e;exact M.reg (by simp [e.1,e.2])
  obtain ⟨u,c,hc,h⟩:=line_lead M.a M.b top
  obtain ⟨v,d,hd,k⟩:=den_lead M
  have hd':(d:ℝ)≠0 := by exact_mod_cast hd
  refine ⟨u-v,c/d,div_ne_zero hc hd,?_⟩
  unfold Shape
  rw [Rat.cast_div]
  apply (h.div k hd').congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (line M.a M.b n/(n:ℝ)^u)/(line M.c M.d n/(n:ℝ)^v) = _
  rw [quotient,zpow_sub₀ (by positivity : (n:ℝ)≠0)]
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

lemma lower_eq (M:Mob) (P:Polynomial ℚ) :
    ∀ᶠ n in atTop, quotient (lower M P) n=quotient M n-val P n := by
  filter_upwards [shape_ne (den_lead M)] with n hn
  have top : line (M.a-P*M.c) (M.b-P*M.d) n =
      line M.a M.b n-val P n*line M.c M.d n := by simp [line,val];ring
  change line (M.a-P*M.c) (M.b-P*M.d) n / line M.c M.d n = _
  rw [top,quotient];field_simp
lemma quotient_start (n:ℕ) : quotient start n=value n := by simp [quotient,start,line,val,value]
lemma quotient_swap (M:Mob) (n:ℕ) : quotient (swap M) n=(quotient M n)⁻¹ := by simp [quotient,swap]
end A080054

namespace A080054
open Polynomial Filter
lemma small_shape {f:Seq} {z:ℤ} {c:ℚ} (h:Shape f z c) (hn:z<0) :
    Tendsto f atTop (nhds 0) := by
  have v:=h.mul ((tendsto_zpow_atTop_zero (𝕜:=ℝ) hn).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop 1] with n hp
  change f n/(n:ℝ)^z*(n:ℝ)^z=f n
  exact div_mul_cancel₀ _ (by positivity)

lemma order_drop {f:Seq} {z u:ℤ} {c:ℚ} (hc:c≠0) (h:Shape f u c)
    (small:Tendsto (fun n:ℕ=>f n/(n:ℝ)^z) atTop (nhds 0)) : u<z := by
  by_contra! ne
  rcases eq_or_lt_of_le ne with rfl|lt
  · have e:=tendsto_nhds_unique h small
    exact hc (by exact_mod_cast e)
  · have a:=small.mul ((tendsto_zpow_atTop_zero (𝕜:=ℝ) (show z-u<0 by omega)).comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at a
    have eq : (fun n:ℕ=>f n/(n:ℝ)^u) =ᶠ[atTop] (fun n:ℕ=>f n/(n:ℝ)^z*(n:ℝ)^(z-u)) := by
      filter_upwards [eventually_ge_atTop 1] with n hp
      rw [zpow_sub₀ (by positivity : (n:ℝ)≠0)]
      field_simp
    have e:=tendsto_nhds_unique h (a.congr' eq.symm)
    exact hc (by exact_mod_cast e)

lemma polynomial_part (f:Seq) (hyp:∀P:Polynomial ℚ,HasLead (fun n=>f n-val P n)) :
    ∃ P:Polynomial ℚ, Tendsto (fun n=>f n-val P n) atTop (nhds 0) ∧
    ((∀ᶠ n in atTop, 0<f n-val P n) ∨ (∀ᶠ n in atTop, f n-val P n<0)) := by
  have go (j:ℕ) : ∀ (P:Polynomial ℚ) (z:ℤ) (c:ℚ), z<(j:ℤ) → c≠0 →
      Shape (fun n=>f n-val P n) z c →
      ∃ Q:Polynomial ℚ, Tendsto (fun n=>f n-val Q n) atTop (nhds 0) ∧
      ((∀ᶠ n in atTop, 0<f n-val Q n) ∨ (∀ᶠ n in atTop, f n-val Q n<0)) := by
    induction j with
    | zero =>
      intro P z c hz hc hs
      exact ⟨P,small_shape hs (by omega),shape_sign hc hs⟩
    | succ j ih =>
      intro P z c hz hc hs
      by_cases hn:z<0
      · exact ⟨P,small_shape hs hn,shape_sign hc hs⟩
      let Q:=P+monomial z.toNat c
      obtain ⟨v,d,hd,he⟩:=hyp Q
      have sm : Tendsto (fun n:ℕ=>(f n-val Q n)/(n:ℝ)^z) atTop (nhds 0) := by
        have h:=hs.sub (tendsto_const_nhds (x:=(c:ℝ)))
        rw [sub_self] at h
        apply h.congr'
        filter_upwards [eventually_ge_atTop 1] with n hp
        simp only [Q,val,eval_add,eval_monomial,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
        have ez:(n:ℝ)^z=(n:ℝ)^z.toNat := by rw [←zpow_natCast,Int.toNat_of_nonneg (by omega)]
        rw [ez]
        field_simp
        ring
      have less:=order_drop hd he sm
      exact ih Q v d (by omega) hd he
  obtain ⟨z,c,hc,hs⟩:=hyp 0
  exact go (z.toNat+1) 0 z c (by omega) hc hs

lemma mob_part (M:Mob) :
    ∃ P:Polynomial ℚ, Tendsto (fun n=>quotient M n-val P n) atTop (nhds 0) ∧
    ((∀ᶠ n in atTop, 0<quotient M n-val P n) ∨ (∀ᶠ n in atTop, quotient M n-val P n<0)) := by
  apply polynomial_part
  intro P
  obtain ⟨z,c,hc,hs⟩:=mob_lead (lower M P)
  exact ⟨z,c,hc,hs.congr' ((lower_eq M P).mono fun n h=>by simp only [h])⟩

lemma digit (M:Mob) :
    ∃ (D:ℕ) (hD:0<D) (Q:Fin D→Polynomial ℚ), ∀ᶠ n in atTop,
      let q:=Q ⟨n%D,Nat.mod_lt _ hD⟩
      ((⌊quotient M n⌋:ℤ):ℚ)=q.eval (n:ℚ) ∧ Int.fract (quotient M n)≠0 ∧
      (Int.fract (quotient M n))⁻¹ = quotient (swap (lower M q)) n := by
  obtain ⟨P,he,hs⟩:=mob_part M
  obtain ⟨D,hD,per⟩:=A080054Period.period P
  let e:=fun n:ℕ=>quotient M n-val P n
  have side (r:Fin D) := A080054Period.floor_side (P.eval (r.val:ℚ)) e he hs
  choose z _ _ floor using side
  let Q:=fun r:Fin D=>P-C (P.eval (r.val:ℚ))+C (z r:ℚ)
  refine ⟨D,hD,Q,?_⟩
  have all' : ∀ᶠ n:ℕ in atTop, ∀r:Fin D,
      ⌊val P r.val+e n⌋=z r ∧ quotient (lower M (Q r)) n=quotient M n-val (Q r) n ∧
      quotient (lower M (Q r)) n≠0 :=
    eventually_all.mpr fun r=>(floor r).and ((lower_eq M (Q r)).and (shape_ne (mob_lead _)))
  filter_upwards [all'] with n hn
  let r:Fin D:=⟨n%D,Nat.mod_lt _ hD⟩
  obtain ⟨h1,h2,h3⟩:=hn r
  obtain ⟨v,hv⟩:=per r.val (n/D)
  change P.eval (((D*(n/D)+n%D):ℕ):ℚ)=_ at hv
  rw [Nat.div_add_mod] at hv
  have vr : val P n=val P r.val+v := by unfold val;exact_mod_cast hv
  have eq : quotient M n=(val P r.val+e n)+v := by dsimp [e];linarith
  have ff : ⌊quotient M n⌋=z r+v := by rw [eq,Int.floor_add_intCast,h1]
  have pq : ((⌊quotient M n⌋:ℤ):ℚ)=(Q r).eval (n:ℚ) := by
    simp only [Q,eval_add,eval_sub,eval_C,hv,ff,Int.cast_add]
    ring
  have pa : (⌊quotient M n⌋:ℝ)=val (Q r) n := by unfold val;exact_mod_cast pq
  have er : Int.fract (quotient M n)=quotient (lower M (Q r)) n := by
    rw [Int.fract,pa,h2]
  exact ⟨pq,er ▸ h3,by rw [quotient_swap,er]⟩
end A080054

namespace A080054
open Polynomial Filter
def residue {D:ℕ} (h:0<D) (n:ℕ) : Fin D := ⟨n%D,Nat.mod_lt _ h⟩

def Built (i:ℕ) : Prop := ∃ (D:ℕ) (hD:0<D) (M:Fin D→Mob), ∀ᶠ n in atTop,
  complete (value n) i=some (quotient (M (residue hD n)) n)

lemma advance (i:ℕ) (h:Built i) : Built (i+1) ∧
    EventualQP (fun n=>(complete (value n) i).map Int.floor) := by
  classical
  obtain ⟨D,hd,M,hit⟩:=h
  choose F hf Q dq using fun r:Fin D=>digit (M r)
  let K:=D * ∏r:Fin D, F r
  have hp:0<K := Nat.mul_pos hd (Finset.prod_pos fun r _=>hf r)
  have dd:D∣K := dvd_mul_right _ _
  have fd (r:Fin D) : F r∣K := dvd_trans (Finset.dvd_prod_of_mem F (Finset.mem_univ r)) (dvd_mul_left _ _)
  let R := fun j:ℕ => residue hd j
  let poly := fun j:ℕ => Q (R j) (residue (hf (R j)) j)
  let mx := fun j:ℕ => swap (lower (M (R j)) (poly j))
  have red (n:ℕ) : R (n%K)=R n := Fin.ext (Nat.mod_mod_of_dvd _ dd)
  have redF (n:ℕ) (r:Fin D) : residue (hf r) (n%K)=residue (hf r) n :=
    Fin.ext (Nat.mod_mod_of_dvd _ (fd r))
  have pick (n:ℕ) : poly (n%K)=poly n := by
    have same (u v:Fin D) (e:u=v) :
        Q u (residue (hf u) (n%K))=Q v (residue (hf v) n) := by
      subst v;rw [redF]
    exact same _ _ (red n)
  have good : ∀ᶠ n in atTop,
      complete (value n) (i+1)=some (quotient (mx (n%K)) n) ∧
      ∃z:ℤ,(complete (value n) i).map Int.floor=some z ∧ (z:ℚ)=(poly (n%K)).eval (n:ℚ) := by
    filter_upwards [hit,eventually_all.mpr dq] with n occ ev
    obtain ⟨fq,ne,nxt⟩:=ev (R n)
    change ((⌊quotient (M (R n)) n⌋:ℤ):ℚ)=(poly n).eval (n:ℚ) at fq
    change _=quotient (mx n) n at nxt
    change complete (value n) i=some (quotient (M (R n)) n) at occ
    have mxred : mx (n%K)=mx n := by simp only [mx,red,pick]
    rw [mxred,pick]
    exact ⟨by simp [complete,occ,ne,nxt],⌊quotient (M (R n)) n⌋,by simp [occ],fq⟩
  refine ⟨⟨K,hp,fun r=>mx r.val,good.mono fun n e=>e.1⟩,K,hp,fun r=>poly r.val,?_⟩
  exact eventually_atTop.mp (good.mono fun n e=>e.2)

lemma built (i:ℕ) : Built i := by
  induction i with
  | zero => exact ⟨1,by decide,fun _=>start,Eventually.of_forall fun n=>by simp [complete,quotient_start]⟩
  | succ i ih => exact (advance i ih).1

theorem eventual_quasipolynomial (i : ℕ) :
    EventualQP (fun n => (complete (value n) i).map Int.floor) :=
  (advance i (built i)).2

end A080054

namespace A080054
open Finset


lemma scaled_tail (a:ℕ→ℚ) (hb:∀j,|(a j:ℝ)|≤2) (L n:ℕ) (hn:2≤n) :
    |ev a n*(n:ℝ)^L-∑j ∈ range L, (a j:ℝ)*(n:ℝ)^(L-j)|≤4 := by
  have h:=summ (a:=a) ⟨2,by norm_num,hb⟩ hn
  have e:=h.sum_add_tsum_nat_add L
  let b:=fun j:ℕ=>a (j+L)
  have np:0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have tail : (∑'j:ℕ,(a (j+L):ℝ)*(1/(n:ℝ))^(j+L)) =
      ev b n*(1/(n:ℝ))^L := by
    rw [ev,←tsum_mul_right]
    apply tsum_congr;intro j;rw [pow_add];ring
  rw [tail] at e
  change _=ev a n at e
  have pre : (∑j ∈ range L,(a j:ℝ)*(1/(n:ℝ))^j)*(n:ℝ)^L=
      ∑j ∈ range L,(a j:ℝ)*(n:ℝ)^(L-j) := by
    rw [sum_mul]
    apply sum_congr rfl;intro j hj
    have p:(n:ℝ)^L=(n:ℝ)^(L-j)*(n:ℝ)^j := by rw [←pow_add,Nat.sub_add_cancel (mem_range.mp hj).le]
    rw [p,div_pow,one_pow]
    field_simp
  rw [←e,add_mul,pre,add_sub_cancel_left,div_pow,one_pow]
  have t:=evTail (a:=b) (by norm_num : (0:ℝ)≤2) (fun j=>hb (j+L)) hn
  rw [show ev b n*(1/(n:ℝ)^L)*(n:ℝ)^L=ev b n by field_simp]
  linarith only [t]

def p1 (x:ℝ):ℝ:=x^22-2*x^21+2*x^18-2*x^13+2*x^6
def p3 (x:ℝ):ℝ:=x^22-2*x^19+2*x^10

lemma digit_step (f:ℝ) (i:ℕ) (a:ℤ) (U V R:ℝ)
    (h:complete f i=some (U/V)) (vp:0<V) (rp:0<R) (rv:R<V) (e:U=(a:ℝ)*V+R) :
    (complete f i).map Int.floor=some a ∧ complete f (i+1)=some (V/R) := by
  have q:U/V=(a:ℝ)+R/V := by rw [e];field_simp
  have qpos:0<R/V:=div_pos rp vp
  have qlt:R/V<1:=(div_lt_one vp).mpr rv
  have d:⌊U/V⌋=a := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have frac:Int.fract (U/V)=R/V := by rw [Int.fract,d,q];ring
  simp [complete,h,d,frac,qpos.ne']


private def denom (x : ℝ) : ℝ := x^20 - x^19 - x^17 + x^14 + x^10 - x^5

private def numer (x : ℝ) : ℝ := x^20 + x^19 + x^17 + x^14 + x^10 + x^5


private lemma scaled_bounds (n : ℕ) (hn : 2 ≤ n) :
    |theta true n * (n:ℝ)^20 - denom n| ≤ 4 ∧
      |theta false n * (n:ℝ)^20 - numer n| ≤ 4 := by
  have wb (s : Bool) (i : ℕ) : |(weight s i:ℝ)| ≤ 2 := by
    unfold weight
    split_ifs <;> simp [abs_pow]
  constructor
  · change |ev (weight true) n * (n:ℝ)^20 - denom n| ≤ 4
    have w0 : weight true 0 = 1 := by decide +kernel
    have w1 : weight true 1 = -1 := by decide +kernel
    have w2 : weight true 2 = 0 := by decide +kernel
    have w3 : weight true 3 = -1 := by decide +kernel
    have w4 : weight true 4 = 0 := by decide +kernel
    have w5 : weight true 5 = 0 := by decide +kernel
    have w6 : weight true 6 = 1 := by decide +kernel
    have w7 : weight true 7 = 0 := by decide +kernel
    have w8 : weight true 8 = 0 := by decide +kernel
    have w9 : weight true 9 = 0 := by decide +kernel
    have w10 : weight true 10 = 1 := by decide +kernel
    have w11 : weight true 11 = 0 := by decide +kernel
    have w12 : weight true 12 = 0 := by decide +kernel
    have w13 : weight true 13 = 0 := by decide +kernel
    have w14 : weight true 14 = 0 := by decide +kernel
    have w15 : weight true 15 = -1 := by decide +kernel
    have w16 : weight true 16 = 0 := by decide +kernel
    have w17 : weight true 17 = 0 := by decide +kernel
    have w18 : weight true 18 = 0 := by decide +kernel
    have w19 : weight true 19 = 0 := by decide +kernel
    convert scaled_tail (weight true) (wb true) 20 n hn using 2
    norm_num [denom,Finset.sum_range_succ,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19]
    <;> ring
  · change |ev (weight false) n * (n:ℝ)^20 - numer n| ≤ 4
    have w0 : weight false 0 = 1 := by decide +kernel
    have w1 : weight false 1 = 1 := by decide +kernel
    have w2 : weight false 2 = 0 := by decide +kernel
    have w3 : weight false 3 = 1 := by decide +kernel
    have w4 : weight false 4 = 0 := by decide +kernel
    have w5 : weight false 5 = 0 := by decide +kernel
    have w6 : weight false 6 = 1 := by decide +kernel
    have w7 : weight false 7 = 0 := by decide +kernel
    have w8 : weight false 8 = 0 := by decide +kernel
    have w9 : weight false 9 = 0 := by decide +kernel
    have w10 : weight false 10 = 1 := by decide +kernel
    have w11 : weight false 11 = 0 := by decide +kernel
    have w12 : weight false 12 = 0 := by decide +kernel
    have w13 : weight false 13 = 0 := by decide +kernel
    have w14 : weight false 14 = 0 := by decide +kernel
    have w15 : weight false 15 = 1 := by decide +kernel
    have w16 : weight false 16 = 0 := by decide +kernel
    have w17 : weight false 17 = 0 := by decide +kernel
    have w18 : weight false 18 = 0 := by decide +kernel
    have w19 : weight false 19 = 0 := by decide +kernel
    convert scaled_tail (weight false) (wb false) 20 n hn using 2
    norm_num [numer,Finset.sum_range_succ,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19]
    <;> ring

/- The finite digit certificates bound the error in each scaled theta series by four. Their margins have positive constant terms and nonnegative coefficients in the shifted parameter. -/
private lemma certified_pos (a b ap an bp bn margin y z py pz : ℝ)
    (hy : |y-py| ≤ 4) (hz : |z-pz| ≤ 4) (hmargin : 0 < margin)
    (hap : 0 ≤ ap) (han : 0 ≤ an) (hbp : 0 ≤ bp) (hbn : 0 ≤ bn)
    (ha : a = ap - an) (hb : b = bp - bn)
    (hm : a*py + b*pz = margin + 4*(ap + an + bp + bn)) :
    0 < a*y + b*z := by
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  have e : a*y + b*z = a*py + b*pz + (ap*(y-py) - an*(y-py)) +
      (bp*(z-pz) - bn*(z-pz)) := by
    rw [ha,hb]
    ring
  rw [e,hm]
  have w₁ := mul_nonneg hap (show 0 ≤ 4 + (y-py) by linarith)
  have w₂ := mul_nonneg han (show 0 ≤ 4 - (y-py) by linarith)
  have w₃ := mul_nonneg hbp (show 0 ≤ 4 + (z-pz) by linarith)
  have w₄ := mul_nonneg hbn (show 0 ≤ 4 - (z-pz) by linarith)
  nlinarith only [hmargin,w₁,w₂,w₃,w₄]

private lemma previous_gt_remainder (a : ℤ) {v r s : ℝ}
    (h : v = (a:ℝ)*r+s) (ha : 1 ≤ a) (hr : 0 < r) (hs : 0 < s) : r < v := by
  have ha' : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have hmul := mul_le_mul_of_nonneg_right ha' hr.le
  linarith only [h,hmul,hs]


private lemma ten_rY (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (1)*y + (0)*z := by
  refine certified_pos _ _ (1) (0) (0) (0)
    (((((((((((((((((((((1048576 * t + 41418752) * t + 776994816) * t + 9204269056) * t + 77216874496) * t + 487642365952) * t + 2405341085696) * t + 9489168662528) * t + 30407384563712) * t + 79924624359424) * t + 173256692990976) * t + 310281633812480) * t + 458253208309760) * t + 555081255550976) * t + 546051118628864) * t + 429524269268960) * t + 263817994043072) * t + 121937761139456) * t + 39897774945792) * t + 8239631562240) * t + 807723334652)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r0 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (-(1))*y + (1)*z := by
  refine certified_pos _ _ (0) (1) (1) (0)
    ((((((((((((((((((((1048576 * t + 39845888) * t + 717488128) * t + 8137474048) * t + 65171095552) * t + 391596998656) * t + 1830780141568) * t + 6814871584768) * t + 20496523460608) * t + 50247627702272) * t + 100821538701312) * t + 165573942050816) * t + 221635344859136) * t + 239706419757056) * t + 206411833278528) * t + 138289356997248) * t + 69509750721024) * t + 24670292153344) * t + 5514738013184) * t + 584115554296)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r1 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (t + 2)*y + (-(t) - 1)*z := by
  refine certified_pos _ _ (t + 2) (0) (0) (t + 1)
    ((((((((((((((((((((524288 * t + 19660800) * t + 349306880) * t + 3908304896) * t + 30874271744) * t + 182963945472) * t + 843516936192) * t + 3095989518336) * t + 9180473196544) * t + 22187526587392) * t + 43886153060352) * t + 71043921399808) * t + 93739490934784) * t + 99932865593280) * t + 84823078993184) * t + 56018886324800) * t + 27757718265088) * t + 9712744779264) * t + 2140777994744) * t + 223607780340)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r2 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (-(2 * t) - 5)*y + (2 * t + 3)*z := by
  refine certified_pos _ _ (0) (2 * t + 5) (2 * t + 3) (0)
    (((((((((((((((((((524288 * t + 18874368) * t + 320864256) * t + 3422552064) * t + 25669107712) * t + 143746269184) * t + 622892548096) * t + 2135577067520) * t + 5872574527488) * t + 13049232580608) * t + 23486099251200) * t + 34156362989568) * t + 39840688570496) * t + 36765675292160) * t + 26251584347648) * t + 13994314190848) * t + 5244802594816) * t + 1233182023664) * t + 136899993568)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r3 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (2 * t^2 + 8 * t + 7)*y + (-(2 * t^2) - 6 * t - 4)*z := by
  refine certified_pos _ _ (2 * t^2 + 8 * t + 7) (0) (0) (2 * t^2 + 6 * t + 4)
    (((((((((((((((((((262144 * t + 9568256) * t + 164888576) * t + 1782611968) * t + 13548568576) * t + 76878118912) * t + 337519902720) * t + 1172321601536) * t + 3265719479296) * t + 7350821228544) * t + 13401459159040) * t + 19742439374720) * t + 23326501730624) * t + 21805819353376) * t + 15772987786304) * t + 8518601479424) * t + 3234760160752) * t + 770695977416) * t + 86707786708)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r4 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (-(2 * t^2) - 10 * t - 12)*y + (2 * t^2 + 8 * t + 7)*z := by
  refine certified_pos _ _ (0) (2 * t^2 + 10 * t + 12) (2 * t^2 + 8 * t + 7) (0)
    (((((((((((((((((((262144 * t + 9306112) * t + 155975680) * t + 1639940096) * t + 12120539136) * t + 66868150272) * t + 285372645376) * t + 963255465984) * t + 2606855048192) * t + 5698411352064) * t + 10084640092160) * t + 14413923614848) * t + 16514186839872) * t + 14959855938784) * t + 10478596561344) * t + 5475712711424) * t + 2010042434032) * t + 462486046136) * t + 50192206772)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r5 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (4 * t^2 + 18 * t + 19)*y + (-(4 * t^2) - 14 * t - 11)*z := by
  refine certified_pos _ _ (4 * t^2 + 18 * t + 19) (0) (0) (4 * t^2 + 14 * t + 11)
    ((((((((((((((((((262144 * t + 8912896) * t + 142671872) * t + 1428029440) * t + 10009968640) * t + 52147257344) * t + 209066135552) * t + 658864431104) * t + 1652409876480) * t + 3316819066880) * t + 5328515759872) * t + 6812314890752) * t + 6845963414592) * t + 5294391224960) * t + 3042888768000) * t + 1224717726688) * t + 308209931136) * t + 36515579784)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r6 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (-(4 * t^3) - 24 * t^2 - 47 * t - 31)*y + (4 * t^3 + 20 * t^2 + 33 * t + 18)*z := by
  refine certified_pos _ _ (0) (4 * t^3 + 24 * t^2 + 47 * t + 31) (4 * t^3 + 20 * t^2 + 33 * t + 18) (0)
    ((((((((((((((((((131072 * t + 4390912) * t + 69238784) * t + 682541056) * t + 4710924288) * t + 24159252480) * t + 95324899328) * t + 295580740608) * t + 729182408704) * t + 1439305265408) * t + 2273092964224) * t + 2855908534528) * t + 2819501299232) * t + 2141316568384) * t + 1208106216672) * t + 477114775888) * t + 117760534720) * t + 13676626748)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r7 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (8 * t^3 + 52 * t^2 + 112 * t + 81)*y + (-(8 * t^3) - 44 * t^2 - 80 * t - 47)*z := by
  refine certified_pos _ _ (8 * t^3 + 52 * t^2 + 112 * t + 81) (0) (0) (8 * t^3 + 44 * t^2 + 80 * t + 47)
    (((((((((((((((((131072 * t + 4194304) * t + 62947328) * t + 588120064) * t + 3828752384) * t + 18416336896) * t + 67702949888) * t + 194045059072) * t + 438208536064) * t + 782329831424) * t + 1100497821696) * t + 1206960816128) * t + 1011758088192) * t + 626676334528) * t + 270488174208) * t + 72688860416) * t + 9162325504)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r8 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (-(8 * t^4) - 64 * t^3 - 188 * t^2 - 240 * t - 112)*y + (8 * t^4 + 56 * t^3 + 144 * t^2 + 160 * t + 65)*z := by
  refine certified_pos _ _ (0) (8 * t^4 + 64 * t^3 + 188 * t^2 + 240 * t + 112) (8 * t^4 + 56 * t^3 + 144 * t^2 + 160 * t + 65) (0)
    (((((((((((((((((65536 * t + 2097152) * t + 31473664) * t + 294051840) * t + 1914163200) * t + 9205612544) * t + 33832731648) * t + 96928813568) * t + 218766897920) * t + 390265311104) * t + 548449896704) * t + 600782394912) * t + 502882145536) * t + 310941707040) * t + 133937738960) * t + 35909346240) * t + 4514300220)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r9 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (16 * t^4 + 136 * t^3 + 428 * t^2 + 592 * t + 305)*y + (-(16 * t^4) - 120 * t^3 - 332 * t^2 - 400 * t - 177)*z := by
  refine certified_pos _ _ (16 * t^4 + 136 * t^3 + 428 * t^2 + 592 * t + 305) (0) (0) (16 * t^4 + 120 * t^3 + 332 * t^2 + 400 * t + 177)
    ((((((((((((((16384 * t + 425984) * t + 5111808) * t + 37486592) * t + 187431936) * t + 674740224) * t + 1799209216) * t + 3598028288) * t + 5396026304) * t + 5993796864) * t + 4792918528) * t + 2612690976) * t + 870161536) * t + 133722232)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_r10 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (-(64 * t^7) - 928 * t^6 - 5760 * t^5 - 19840 * t^4 - 40952 * t^3 - 50640 * t^2 - 34721 * t - 10177)*y + (64 * t^7 + 864 * t^6 + 4992 * t^5 + 15984 * t^4 + 30592 * t^3 + 34948 * t^2 + 22033 * t + 5906)*z := by
  refine certified_pos _ _ (0) (64 * t^7 + 928 * t^6 + 5760 * t^5 + 19840 * t^4 + 40952 * t^3 + 50640 * t^2 + 34721 * t + 10177) (64 * t^7 + 864 * t^6 + 4992 * t^5 + 15984 * t^4 + 30592 * t^3 + 34948 * t^2 + 22033 * t + 5906) (0)
    ((((((((((((((8192 * t + 221184) * t + 2752512) * t + 20907008) * t + 108154368) * t + 402434816) * t + 1108201088) * t + 2286861120) * t + 3536585952) * t + 4048325120) * t + 3334200608) * t + 1871005872) * t + 641175352) * t + 101339316)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_diff (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (4 + 2*t)| ≤ 4) (hz : |z-numer (4 + 2*t)| ≤ 4) :
    0 < (64 * t^7 + 928 * t^6 + 5760 * t^5 + 19856 * t^4 + 41088 * t^3 + 51068 * t^2 + 35313 * t + 10482)*y + (-(64 * t^7) - 864 * t^6 - 4992 * t^5 - 16000 * t^4 - 30712 * t^3 - 35280 * t^2 - 22433 * t - 6083)*z := by
  refine certified_pos _ _ (64 * t^7 + 928 * t^6 + 5760 * t^5 + 19856 * t^4 + 41088 * t^3 + 51068 * t^2 + 35313 * t + 10482) (0) (0) (64 * t^7 + 864 * t^6 + 4992 * t^5 + 16000 * t^4 + 30712 * t^3 + 35280 * t^2 + 22433 * t + 6083)
    ((((((((((((((8192 * t + 204800) * t + 2359296) * t + 16579584) * t + 79277568) * t + 272305408) * t + 691007104) * t + 1311152832) * t + 1859354336) * t + 1945185152) * t + 1458145568) * t + 741000400) * t + 228532152) * t + 32254252)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma ten_result (k : ℕ) :
    (complete (value (2*(2 + 1*k))) 10).map Int.floor = some (4 * (k:ℤ)^3 + 24 * (k:ℤ)^2 + 49 * (k:ℤ) + 33) := by
  let t : ℝ := k
  let y : ℝ := theta true (2*(2 + 1*k)) * (↑(2*(2 + 1*k)):ℝ)^20
  let z : ℝ := theta false (2*(2 + 1*k)) * (↑(2*(2 + 1*k)):ℝ)^20
  let f := value (2*(2 + 1*k))
  have ht : 0 ≤ t := by positivity
  have hyz : |y-denom (4 + 2*t)| ≤ 4 ∧ |z-numer (4 + 2*t)| ≤ 4 := by
    have h := scaled_bounds (2*(2 + 1*k)) (by omega)
    simpa [y,z,t,Nat.cast_add,Nat.cast_mul,add_mul,mul_add,mul_assoc,←mul_assoc] using h
  let rY : ℝ := y
  let rZ : ℝ := z
  have py : 0 < rY := by simpa [rY] using ten_rY t y z ht hyz.1 hyz.2
  have h0 : complete f 0 = some (rZ/rY) := by
    change some (theta false (2*(2 + 1*k)) / theta true (2*(2 + 1*k))) = _
    dsimp only [rY,rZ,y,z]
    rw [mul_div_mul_right _ _ (by positivity : (↑(2*(2 + 1*k)):ℝ)^20 ≠ 0)]


  let r0 : ℝ := (-(1))*y + (1)*z
  have p0 : 0 < r0 := ten_r0 t y z ht hyz.1 hyz.2

  let r1 : ℝ := (t + 2)*y + (-(t) - 1)*z
  have p1 : 0 < r1 := ten_r1 t y z ht hyz.1 hyz.2

  let r2 : ℝ := (-(2 * t) - 5)*y + (2 * t + 3)*z
  have p2 : 0 < r2 := ten_r2 t y z ht hyz.1 hyz.2

  let r3 : ℝ := (2 * t^2 + 8 * t + 7)*y + (-(2 * t^2) - 6 * t - 4)*z
  have p3 : 0 < r3 := ten_r3 t y z ht hyz.1 hyz.2

  let r4 : ℝ := (-(2 * t^2) - 10 * t - 12)*y + (2 * t^2 + 8 * t + 7)*z
  have p4 : 0 < r4 := ten_r4 t y z ht hyz.1 hyz.2

  let r5 : ℝ := (4 * t^2 + 18 * t + 19)*y + (-(4 * t^2) - 14 * t - 11)*z
  have p5 : 0 < r5 := ten_r5 t y z ht hyz.1 hyz.2

  let r6 : ℝ := (-(4 * t^3) - 24 * t^2 - 47 * t - 31)*y + (4 * t^3 + 20 * t^2 + 33 * t + 18)*z
  have p6 : 0 < r6 := ten_r6 t y z ht hyz.1 hyz.2

  let r7 : ℝ := (8 * t^3 + 52 * t^2 + 112 * t + 81)*y + (-(8 * t^3) - 44 * t^2 - 80 * t - 47)*z
  have p7 : 0 < r7 := ten_r7 t y z ht hyz.1 hyz.2

  let r8 : ℝ := (-(8 * t^4) - 64 * t^3 - 188 * t^2 - 240 * t - 112)*y + (8 * t^4 + 56 * t^3 + 144 * t^2 + 160 * t + 65)*z
  have p8 : 0 < r8 := ten_r8 t y z ht hyz.1 hyz.2

  let r9 : ℝ := (16 * t^4 + 136 * t^3 + 428 * t^2 + 592 * t + 305)*y + (-(16 * t^4) - 120 * t^3 - 332 * t^2 - 400 * t - 177)*z
  have p9 : 0 < r9 := ten_r9 t y z ht hyz.1 hyz.2

  let r10 : ℝ := (-(64 * t^7) - 928 * t^6 - 5760 * t^5 - 19840 * t^4 - 40952 * t^3 - 50640 * t^2 - 34721 * t - 10177)*y + (64 * t^7 + 864 * t^6 + 4992 * t^5 + 15984 * t^4 + 30592 * t^3 + 34948 * t^2 + 22033 * t + 5906)*z
  have p10 : 0 < r10 := ten_r10 t y z ht hyz.1 hyz.2

  have e0 : rZ = ((1 : ℤ) : ℝ) * rY + r0 := by
    dsimp only [rZ,rY,r0,t]
    push_cast
    ring

  have e1 : rY = (((k:ℤ) + 1 : ℤ) : ℝ) * r0 + r1 := by
    dsimp only [rY,r0,r1,t]
    push_cast
    ring

  have e2 : r0 = ((2 : ℤ) : ℝ) * r1 + r2 := by
    dsimp only [r0,r1,r2,t]
    push_cast
    ring

  have e3 : r1 = (((k:ℤ) + 1 : ℤ) : ℝ) * r2 + r3 := by
    dsimp only [r1,r2,r3,t]
    push_cast
    ring

  have e4 : r2 = ((1 : ℤ) : ℝ) * r3 + r4 := by
    dsimp only [r2,r3,r4,t]
    push_cast
    ring

  have e5 : r3 = ((1 : ℤ) : ℝ) * r4 + r5 := by
    dsimp only [r3,r4,r5,t]
    push_cast
    ring

  have e6 : r4 = (((k:ℤ) + 1 : ℤ) : ℝ) * r5 + r6 := by
    dsimp only [r4,r5,r6,t]
    push_cast
    ring

  have e7 : r5 = ((2 : ℤ) : ℝ) * r6 + r7 := by
    dsimp only [r5,r6,r7,t]
    push_cast
    ring

  have e8 : r6 = (((k:ℤ) + 1 : ℤ) : ℝ) * r7 + r8 := by
    dsimp only [r6,r7,r8,t]
    push_cast
    ring

  have e9 : r7 = ((2 : ℤ) : ℝ) * r8 + r9 := by
    dsimp only [r7,r8,r9,t]
    push_cast
    ring

  have e10 : r8 = ((4 * (k:ℤ)^3 + 24 * (k:ℤ)^2 + 49 * (k:ℤ) + 33 : ℤ) : ℝ) * r9 + r10 := by
    dsimp only [r8,r9,r10,t]
    push_cast
    ring

  have lt0 : r0 < rY :=
    previous_gt_remainder _ e1 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p0 p1

  obtain ⟨_, h1⟩ :=
    digit_step f 0 _ _ _ _ h0 py p0 lt0 e0

  have lt1 : r1 < r0 :=
    previous_gt_remainder _ e2 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p1 p2

  obtain ⟨_, h2⟩ :=
    digit_step f 1 _ _ _ _ h1 p0 p1 lt1 e1

  have lt2 : r2 < r1 :=
    previous_gt_remainder _ e3 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p2 p3

  obtain ⟨_, h3⟩ :=
    digit_step f 2 _ _ _ _ h2 p1 p2 lt2 e2

  have lt3 : r3 < r2 :=
    previous_gt_remainder _ e4 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p3 p4

  obtain ⟨_, h4⟩ :=
    digit_step f 3 _ _ _ _ h3 p2 p3 lt3 e3

  have lt4 : r4 < r3 :=
    previous_gt_remainder _ e5 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p4 p5

  obtain ⟨_, h5⟩ :=
    digit_step f 4 _ _ _ _ h4 p3 p4 lt4 e4

  have lt5 : r5 < r4 :=
    previous_gt_remainder _ e6 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p5 p6

  obtain ⟨_, h6⟩ :=
    digit_step f 5 _ _ _ _ h5 p4 p5 lt5 e5

  have lt6 : r6 < r5 :=
    previous_gt_remainder _ e7 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p6 p7

  obtain ⟨_, h7⟩ :=
    digit_step f 6 _ _ _ _ h6 p5 p6 lt6 e6

  have lt7 : r7 < r6 :=
    previous_gt_remainder _ e8 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p7 p8

  obtain ⟨_, h8⟩ :=
    digit_step f 7 _ _ _ _ h7 p6 p7 lt7 e7

  have lt8 : r8 < r7 :=
    previous_gt_remainder _ e9 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p8 p9

  obtain ⟨_, h9⟩ :=
    digit_step f 8 _ _ _ _ h8 p7 p8 lt8 e8

  have lt9 : r9 < r8 :=
    previous_gt_remainder _ e10 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p9 p10

  obtain ⟨_, h10⟩ :=
    digit_step f 9 _ _ _ _ h9 p8 p9 lt9 e9

  have pdiff : 0 < r9 - r10 := by
    have hp := ten_diff t y z ht hyz.1 hyz.2
    have eq : r9 - r10 = (64 * t^7 + 928 * t^6 + 5760 * t^5 + 19856 * t^4 + 41088 * t^3 + 51068 * t^2 + 35313 * t + 10482)*y + (-(64 * t^7) - 864 * t^6 - 4992 * t^5 - 16000 * t^4 - 30712 * t^3 - 35280 * t^2 - 22433 * t - 6083)*z := by
      dsimp only [r9,r10]
      ring
    rw [eq]
    exact hp
  have lt10 : r10 < r9 := sub_pos.mp pdiff

  obtain ⟨hDigit, h11⟩ :=
    digit_step f 10 _ _ _ _ h10 p9 p10 lt10 e10

  exact hDigit


private lemma fifteenEven_rY (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (1)*y + (0)*z := by
  refine certified_pos _ _ (1) (0) (0) (0)
    (((((((((((((((((((((1099511627776 * t + 43705587204096) * t + 825183476645888) * t + 9839512377098240) * t + 83102703735013376) * t + 528442330739376128) * t + 2625118096444096512) * t + 10432004703645597696) * t + 33681130884163436544) * t + 89220856979986055168) * t + 194972953184316686336) * t + 352103301994382360576) * t + 524555780250337804288) * t + 641164226810972471296) * t + 636707018261754019840) * t + 505787445887222414336) * t + 313872458746976786432) * t + 146644159393846747136) * t + 48526386052554735616) * t + 10141011252625719296) * t + 1006558915837526012)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r0 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (-(1))*y + (1)*z := by
  refine certified_pos _ _ (0) (1) (1) (0)
    ((((((((((((((((((((549755813888 * t + 20890720927744) * t + 376067336437760) * t + 4262875300364288) * t + 34112348251750400) * t + 204748856301191168) * t + 955930802351243264) * t + 3552544059576811520) * t + 10664435956683112448) * t + 26087628607124930560) * t + 52218023818523836416) * t + 85525432801718960128) * t + 114147954680355880960) * t + 123062548667759067136) * t + 105606596512071026688) * t + 70493719067323551744) * t + 35294710279702659072) * t + 12474970967816437760) * t + 2776469170274074624) * t + 292733975779147768)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r1 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (2 * t + 4)*y + (-(2 * t) - 3)*z := by
  refine certified_pos _ _ (2 * t + 4) (0) (0) (2 * t + 3)
    ((((((((((((((((((((274877906944 * t + 10376640987136) * t + 185559767056384) * t + 2089381330419712) * t + 16607573381742592) * t + 99009922838036480) * t + 459124177438244864) * t + 1694626792066777088) * t + 5052291895686856704) * t + 12274019725894221824) * t + 24398364935372931072) * t + 39683572484469161984) * t + 52595265434386694144) * t + 56306179234334765056) * t + 47980218216362230784) * t + 31801880985600813056) * t + 15810086619105894400) * t + 5548534808557273088) * t + 1226135790245199856) * t + 128356988500082660)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r2 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (-(4 * t) - 9)*y + (4 * t + 7)*z := by
  refine certified_pos _ _ (0) (4 * t + 9) (4 * t + 7) (0)
    (((((((((((((((((((137438953472 * t + 4947802324992) * t + 84112639524864) * t + 897201488265216) * t + 6729010625118208) * t + 37682447474753536) * t + 163290475443257344) * t + 559852165309399040) * t + 1539589155336486912) * t + 3421293947777974272) * t + 6158287832780636160) * t + 8957423811582492672) * t + 10450190199089537024) * t + 9646160079346565120) * t + 6889957096121925632) * t + 3674537041490870272) * t + 1377901350701891584) * t + 324197589783674848) * t + 36019998778982336)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r3 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (8 * t^2 + 32 * t + 31)*y + (-(8 * t^2) - 28 * t - 24)*z := by
  refine certified_pos _ _ (8 * t^2 + 32 * t + 31) (0) (0) (8 * t^2 + 28 * t + 24)
    (((((((((((((((((((68719476736 * t + 2491081031680) * t + 42640435314688) * t + 457947666710528) * t + 3457996013174784) * t + 19495884127469568) * t + 85051035118206976) * t + 293557089085685760) * t + 812664364328812544) * t + 1817907426477735936) * t + 3293861362962268160) * t + 4822613601460142080) * t + 5663288478373023744) * t + 5261823786078684160) * t + 3782935614253295616) * t + 2030672793229500416) * t + 766435576884248512) * t + 181503023336210192) * t + 20296992163135268)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r4 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (-(8 * t^2) - 36 * t - 40)*y + (8 * t^2 + 32 * t + 31)*z := by
  refine certified_pos _ _ (0) (8 * t^2 + 36 * t + 40) (8 * t^2 + 32 * t + 31) (0)
    (((((((((((((((((((68719476736 * t + 2456721293312) * t + 41472204210176) * t + 439253821554688) * t + 3271014611943424) * t + 18186563347283968) * t + 78239440325050368) * t + 266295076223713280) * t + 726924791007674368) * t + 1603386521300238336) * t + 2864426469818368000) * t + 4134810210122350592) * t + 4786901720716513280) * t + 4384336293267880960) * t + 3107021481868630016) * t + 1643864248261369856) * t + 611465773817642944) * t + 142694566447464176) * t + 15723006615846628)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r5 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (16 * t^2 + 68 * t + 71)*y + (-(16 * t^2) - 60 * t - 55)*z := by
  refine certified_pos _ _ (16 * t^2 + 68 * t + 71) (0) (0) (16 * t^2 + 60 * t + 55)
    ((((((((((((((((((34359738368 * t + 1168231104512) * t + 18693845155840) * t + 186981401231360) * t + 1309320780185600) * t + 6811594793156608) * t + 27262012861972480) * t + 85739573321138176) * t + 214520905177497600) * t + 429434893143900160) * t + 687803391337791488) * t + 876386757656510464) * t + 877487492810803200) * t + 675914132384665600) * t + 386808544968130560) * t + 154969803066605440) * t + 38808456888745472) * t + 4573985547288072)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r6 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (-(32 * t^3) - 192 * t^2 - 382 * t - 253)*y + (32 * t^3 + 176 * t^2 + 322 * t + 196)*z := by
  refine certified_pos _ _ (0) (32 * t^3 + 192 * t^2 + 382 * t + 253) (32 * t^3 + 176 * t^2 + 322 * t + 196) (0)
    ((((((((((((((((((17179869184 * t + 579820584960) * t + 9209483624448) * t + 91428847878144) * t + 635411420413952) * t + 3280630221635584) * t + 13029890995519488) * t + 40664260689264640) * t + 100954019479945216) * t + 200515007711084544) * t + 318626520795955200) * t + 402766462125375488) * t + 400045550066140160) * t + 305661994778372096) * t + 173499007223766784) * t + 68939450840332864) * t + 17121224686646528) * t + 2001049973979388)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r7 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (64 * t^3 + 400 * t^2 + 832 * t + 577)*y + (-(64 * t^3) - 368 * t^2 - 704 * t - 447)*z := by
  refine certified_pos _ _ (64 * t^3 + 400 * t^2 + 832 * t + 577) (0) (0) (64 * t^3 + 368 * t^2 + 704 * t + 447)
    (((((((((((((((((8589934592 * t + 274877906944) * t + 4123705475072) * t + 38497939357696) * t + 250334349885440) * t + 1202230870933504) * t + 4411051942608896) * t + 12612866217607168) * t + 28404877721731072) * t + 50550349745881088) * t + 70853833405759488) * t + 77396392678522880) * t + 64590142827921408) * t + 39810530520595968) * t + 17090901385933824) * t + 4566007515441152) * t + 571885599322112)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r8 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (-(128 * t^4) - 1024 * t^3 - 3056 * t^2 - 4032 * t - 1984)*y + (128 * t^4 + 960 * t^3 + 2688 * t^2 + 3328 * t + 1537)*z := by
  refine certified_pos _ _ (0) (128 * t^4 + 1024 * t^3 + 3056 * t^2 + 4032 * t + 1984) (128 * t^4 + 960 * t^3 + 2688 * t^2 + 3328 * t + 1537) (0)
    (((((((((((((((((4294967296 * t + 137438953472) * t + 2061852737536) * t + 19248902569984) * t + 125165430112256) * t + 601094497501184) * t + 2205372426223616) * t + 6305665383661568) * t + 14199675054129152) * t + 25267804746792960) * t + 35412176551051264) * t + 38676086374728704) * t + 32270505253413888) * t + 19885612890095872) * t + 8534731651606080) * t + 2279430941625600) * t + 285393175988476)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r9 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (256 * t^4 + 2112 * t^3 + 6512 * t^2 + 8896 * t + 4545)*y + (-(256 * t^4) - 1984 * t^3 - 5744 * t^2 - 7360 * t - 3521)*z := by
  refine certified_pos _ _ (256 * t^4 + 2112 * t^3 + 6512 * t^2 + 8896 * t + 4545) (0) (0) (256 * t^4 + 1984 * t^3 + 5744 * t^2 + 7360 * t + 3521)
    ((((((((((((((134217728 * t + 3489660928) * t + 41875931136) * t + 307090161664) * t + 1535450284032) * t + 5527613472768) * t + 14740252295168) * t + 29480303656960) * t + 44219929065472) * t + 49132321089536) * t + 39304740372480) * t + 21438082629760) * t + 7145632072192) * t + 1099247288824)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r10 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (-(8192 * t^7) - 116736 * t^6 - 712704 * t^5 - 2416640 * t^4 - 4915136 * t^3 - 5996160 * t^2 - 4062466 * t - 1179139)*y + (8192 * t^7 + 112640 * t^6 + 663552 * t^5 + 2170624 * t^4 + 4257792 * t^3 + 5007376 * t^2 + 3268674 * t + 913476)*z := by
  refine certified_pos _ _ (0) (8192 * t^7 + 116736 * t^6 + 712704 * t^5 + 2416640 * t^4 + 4915136 * t^3 + 5996160 * t^2 + 4062466 * t + 1179139) (8192 * t^7 + 112640 * t^6 + 663552 * t^5 + 2170624 * t^4 + 4257792 * t^3 + 5007376 * t^2 + 3268674 * t + 913476) (0)
    ((((((((((((((67108864 * t + 1778384896) * t + 21743271936) * t + 162404499456) * t + 826801913856) * t + 3029746515968) * t + 8221535191040) * t + 16727941681152) * t + 25519999532032) * t + 28832179526656) * t + 23447894065408) * t + 12998703195584) * t + 4402722851568) * t + 688111470308)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r11 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (8192 * t^7 + 116736 * t^6 + 712704 * t^5 + 2416896 * t^4 + 4917248 * t^3 + 6002672 * t^2 + 4071362 * t + 1183684)*y + (-(8192 * t^7) - 112640 * t^6 - 663552 * t^5 - 2170880 * t^4 - 4259776 * t^3 - 5013120 * t^2 - 3276034 * t - 916997)*z := by
  refine certified_pos _ _ (8192 * t^7 + 116736 * t^6 + 712704 * t^5 + 2416896 * t^4 + 4917248 * t^3 + 6002672 * t^2 + 4071362 * t + 1183684) (0) (0) (8192 * t^7 + 112640 * t^6 + 663552 * t^5 + 2170880 * t^4 + 4259776 * t^3 + 5013120 * t^2 + 3276034 * t + 916997)
    ((((((((((((((67108864 * t + 1711276032) * t + 20132659200) * t + 144685662208) * t + 708648370176) * t + 2497866956800) * t + 6518716973056) * t + 12752360140800) * t + 18699918523392) * t + 20300104864768) * t + 15856772923648) * t + 8439291405888) * t + 2742850571504) * t + 411119077596)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r12 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (-(16384 * t^7) - 233472 * t^6 - 1425408 * t^5 - 4833536 * t^4 - 9832384 * t^3 - 11998832 * t^2 - 8133828 * t - 2362823)*y + (16384 * t^7 + 225280 * t^6 + 1327104 * t^5 + 4341504 * t^4 + 8517568 * t^3 + 10020496 * t^2 + 6544708 * t + 1830473)*z := by
  refine certified_pos _ _ (0) (16384 * t^7 + 233472 * t^6 + 1425408 * t^5 + 4833536 * t^4 + 9832384 * t^3 + 11998832 * t^2 + 8133828 * t + 2362823) (16384 * t^7 + 225280 * t^6 + 1327104 * t^5 + 4341504 * t^4 + 8517568 * t^3 + 10020496 * t^2 + 6544708 * t + 1830473) (0)
    (((((((((((((67108864 * t + 1610612736) * t + 17718837248) * t + 118153543680) * t + 531879559168) * t + 1702818086912) * t + 3975579705344) * t + 6820069998592) * t + 8532037959680) * t + 7591047725568) * t + 4559323663360) * t + 1659813500896) * t + 276975587264)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r13 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (16384 * t^8 + 258048 * t^7 + 1775616 * t^6 + 6971648 * t^5 + 17082816 * t^4 + 26748464 * t^3 + 26135332 * t^2 + 14568013 * t + 3546507)*y + (-(16384 * t^8) - 249856 * t^7 - 1665024 * t^6 - 6332160 * t^5 - 15029952 * t^4 - 22797840 * t^3 - 21578324 * t^2 - 11651215 * t - 2747470)*z := by
  refine certified_pos _ _ (16384 * t^8 + 258048 * t^7 + 1775616 * t^6 + 6971648 * t^5 + 17082816 * t^4 + 26748464 * t^3 + 26135332 * t^2 + 14568013 * t + 3546507) (0) (0) (16384 * t^8 + 249856 * t^7 + 1665024 * t^6 + 6332160 * t^5 + 15029952 * t^4 + 22797840 * t^3 + 21578324 * t^2 + 11651215 * t + 2747470)
    (((((((((((((33554432 * t + 803209216) * t + 8813281280) * t + 58615267328) * t + 263169048576) * t + 840315248640) * t + 1956684746752) * t + 3347715144704) * t + 4176798979584) * t + 3706078580480) * t + 2219860658720) * t + 805910508688) * t + 134109943964)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r14 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (-(32768 * t^8) - 532480 * t^7 - 3784704 * t^6 - 15368704 * t^5 - 38999168 * t^4 - 63329312 * t^3 - 64269496 * t^2 - 37269854 * t - 9455837)*y + (32768 * t^8 + 516096 * t^7 + 3555328 * t^6 + 13991424 * t^5 + 34401408 * t^4 + 54113248 * t^3 + 53177144 * t^2 + 29847138 * t + 7325413)*z := by
  refine certified_pos _ _ (0) (32768 * t^8 + 532480 * t^7 + 3784704 * t^6 + 15368704 * t^5 + 38999168 * t^4 + 63329312 * t^3 + 64269496 * t^2 + 37269854 * t + 9455837) (32768 * t^8 + 516096 * t^7 + 3555328 * t^6 + 13991424 * t^5 + 34401408 * t^4 + 54113248 * t^3 + 53177144 * t^2 + 29847138 * t + 7325413) (0)
    ((((((((((((4194304 * t + 92274688) * t + 923009024) * t + 5540937728) * t + 22179463168) * t + 62155161600) * t + 124426848256) * t + 177926196224) * t + 178097823744) * t + 118838927424) * t + 47572975872) * t + 8654995704)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_r15 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (262144 * t^9 + 4767744 * t^8 + 38522880 * t^7 + 181495808 * t^6 + 549495552 * t^5 + 1108704832 * t^4 + 1490844112 * t^3 + 1288336604 * t^2 + 649262519 * t + 145384062)*y + (-(262144 * t^9) - 4636672 * t^8 - 36433920 * t^7 - 166926336 * t^6 - 491414784 * t^5 - 963957056 * t^4 - 1259913712 * t^3 - 1058012588 * t^2 - 517961589 * t - 112628665)*z := by
  refine certified_pos _ _ (262144 * t^9 + 4767744 * t^8 + 38522880 * t^7 + 181495808 * t^6 + 549495552 * t^5 + 1108704832 * t^4 + 1490844112 * t^3 + 1288336604 * t^2 + 649262519 * t + 145384062) (0) (0) (262144 * t^9 + 4636672 * t^8 + 36433920 * t^7 + 166926336 * t^6 + 491414784 * t^5 + 963957056 * t^4 + 1259913712 * t^3 + 1058012588 * t^2 + 517961589 * t + 112628665)
    ((((((((((((2097152 * t + 45088768) * t + 438435840) * t + 2544304128) * t + 9786417152) * t + 26182684672) * t + 49681998848) * t + 66799053312) * t + 62290112768) * t + 38303856096) * t + 13947865936) * t + 2271258404)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_diff (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (8 + 4*t)| ≤ 4) (hz : |z-numer (8 + 4*t)| ≤ 4) :
    0 < (-(262144 * t^9) - 4800512 * t^8 - 39055360 * t^7 - 185280512 * t^6 - 564864256 * t^5 - 1147704000 * t^4 - 1554173424 * t^3 - 1352606100 * t^2 - 686532373 * t - 154839899)*y + (262144 * t^9 + 4669440 * t^8 + 36950016 * t^7 + 170481664 * t^6 + 505406208 * t^5 + 998358464 * t^4 + 1314026960 * t^3 + 1111189732 * t^2 + 547808727 * t + 119954078)*z := by
  refine certified_pos _ _ (0) (262144 * t^9 + 4800512 * t^8 + 39055360 * t^7 + 185280512 * t^6 + 564864256 * t^5 + 1147704000 * t^4 + 1554173424 * t^3 + 1352606100 * t^2 + 686532373 * t + 154839899) (262144 * t^9 + 4669440 * t^8 + 36950016 * t^7 + 170481664 * t^6 + 505406208 * t^5 + 998358464 * t^4 + 1314026960 * t^3 + 1111189732 * t^2 + 547808727 * t + 119954078) (0)
    ((((((((((((2097152 * t + 47185920) * t + 480378880) * t + 2921398272) * t + 11793391616) * t + 33185099776) * t + 66417566720) * t + 94545847808) * t + 93801648384) * t + 61764277792) * t + 24287317072) * t + 4319635484)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenEven_result (k : ℕ) :
    (complete (value (2*(4 + 2*k))) 15).map Int.floor = some (8 * (k:ℤ) + 15) := by
  let t : ℝ := k
  let y : ℝ := theta true (2*(4 + 2*k)) * (↑(2*(4 + 2*k)):ℝ)^20
  let z : ℝ := theta false (2*(4 + 2*k)) * (↑(2*(4 + 2*k)):ℝ)^20
  let f := value (2*(4 + 2*k))
  have ht : 0 ≤ t := by positivity
  have hyz : |y-denom (8 + 4*t)| ≤ 4 ∧ |z-numer (8 + 4*t)| ≤ 4 := by
    have h := scaled_bounds (2*(4 + 2*k)) (by omega)
    simpa [y,z,t,Nat.cast_add,Nat.cast_mul,add_mul,mul_add,mul_assoc,←mul_assoc] using h
  let rY : ℝ := y
  let rZ : ℝ := z
  have py : 0 < rY := by simpa [rY] using fifteenEven_rY t y z ht hyz.1 hyz.2
  have h0 : complete f 0 = some (rZ/rY) := by
    change some (theta false (2*(4 + 2*k)) / theta true (2*(4 + 2*k))) = _
    dsimp only [rY,rZ,y,z]
    rw [mul_div_mul_right _ _ (by positivity : (↑(2*(4 + 2*k)):ℝ)^20 ≠ 0)]


  let r0 : ℝ := (-(1))*y + (1)*z
  have p0 : 0 < r0 := fifteenEven_r0 t y z ht hyz.1 hyz.2

  let r1 : ℝ := (2 * t + 4)*y + (-(2 * t) - 3)*z
  have p1 : 0 < r1 := fifteenEven_r1 t y z ht hyz.1 hyz.2

  let r2 : ℝ := (-(4 * t) - 9)*y + (4 * t + 7)*z
  have p2 : 0 < r2 := fifteenEven_r2 t y z ht hyz.1 hyz.2

  let r3 : ℝ := (8 * t^2 + 32 * t + 31)*y + (-(8 * t^2) - 28 * t - 24)*z
  have p3 : 0 < r3 := fifteenEven_r3 t y z ht hyz.1 hyz.2

  let r4 : ℝ := (-(8 * t^2) - 36 * t - 40)*y + (8 * t^2 + 32 * t + 31)*z
  have p4 : 0 < r4 := fifteenEven_r4 t y z ht hyz.1 hyz.2

  let r5 : ℝ := (16 * t^2 + 68 * t + 71)*y + (-(16 * t^2) - 60 * t - 55)*z
  have p5 : 0 < r5 := fifteenEven_r5 t y z ht hyz.1 hyz.2

  let r6 : ℝ := (-(32 * t^3) - 192 * t^2 - 382 * t - 253)*y + (32 * t^3 + 176 * t^2 + 322 * t + 196)*z
  have p6 : 0 < r6 := fifteenEven_r6 t y z ht hyz.1 hyz.2

  let r7 : ℝ := (64 * t^3 + 400 * t^2 + 832 * t + 577)*y + (-(64 * t^3) - 368 * t^2 - 704 * t - 447)*z
  have p7 : 0 < r7 := fifteenEven_r7 t y z ht hyz.1 hyz.2

  let r8 : ℝ := (-(128 * t^4) - 1024 * t^3 - 3056 * t^2 - 4032 * t - 1984)*y + (128 * t^4 + 960 * t^3 + 2688 * t^2 + 3328 * t + 1537)*z
  have p8 : 0 < r8 := fifteenEven_r8 t y z ht hyz.1 hyz.2

  let r9 : ℝ := (256 * t^4 + 2112 * t^3 + 6512 * t^2 + 8896 * t + 4545)*y + (-(256 * t^4) - 1984 * t^3 - 5744 * t^2 - 7360 * t - 3521)*z
  have p9 : 0 < r9 := fifteenEven_r9 t y z ht hyz.1 hyz.2

  let r10 : ℝ := (-(8192 * t^7) - 116736 * t^6 - 712704 * t^5 - 2416640 * t^4 - 4915136 * t^3 - 5996160 * t^2 - 4062466 * t - 1179139)*y + (8192 * t^7 + 112640 * t^6 + 663552 * t^5 + 2170624 * t^4 + 4257792 * t^3 + 5007376 * t^2 + 3268674 * t + 913476)*z
  have p10 : 0 < r10 := fifteenEven_r10 t y z ht hyz.1 hyz.2

  let r11 : ℝ := (8192 * t^7 + 116736 * t^6 + 712704 * t^5 + 2416896 * t^4 + 4917248 * t^3 + 6002672 * t^2 + 4071362 * t + 1183684)*y + (-(8192 * t^7) - 112640 * t^6 - 663552 * t^5 - 2170880 * t^4 - 4259776 * t^3 - 5013120 * t^2 - 3276034 * t - 916997)*z
  have p11 : 0 < r11 := fifteenEven_r11 t y z ht hyz.1 hyz.2

  let r12 : ℝ := (-(16384 * t^7) - 233472 * t^6 - 1425408 * t^5 - 4833536 * t^4 - 9832384 * t^3 - 11998832 * t^2 - 8133828 * t - 2362823)*y + (16384 * t^7 + 225280 * t^6 + 1327104 * t^5 + 4341504 * t^4 + 8517568 * t^3 + 10020496 * t^2 + 6544708 * t + 1830473)*z
  have p12 : 0 < r12 := fifteenEven_r12 t y z ht hyz.1 hyz.2

  let r13 : ℝ := (16384 * t^8 + 258048 * t^7 + 1775616 * t^6 + 6971648 * t^5 + 17082816 * t^4 + 26748464 * t^3 + 26135332 * t^2 + 14568013 * t + 3546507)*y + (-(16384 * t^8) - 249856 * t^7 - 1665024 * t^6 - 6332160 * t^5 - 15029952 * t^4 - 22797840 * t^3 - 21578324 * t^2 - 11651215 * t - 2747470)*z
  have p13 : 0 < r13 := fifteenEven_r13 t y z ht hyz.1 hyz.2

  let r14 : ℝ := (-(32768 * t^8) - 532480 * t^7 - 3784704 * t^6 - 15368704 * t^5 - 38999168 * t^4 - 63329312 * t^3 - 64269496 * t^2 - 37269854 * t - 9455837)*y + (32768 * t^8 + 516096 * t^7 + 3555328 * t^6 + 13991424 * t^5 + 34401408 * t^4 + 54113248 * t^3 + 53177144 * t^2 + 29847138 * t + 7325413)*z
  have p14 : 0 < r14 := fifteenEven_r14 t y z ht hyz.1 hyz.2

  let r15 : ℝ := (262144 * t^9 + 4767744 * t^8 + 38522880 * t^7 + 181495808 * t^6 + 549495552 * t^5 + 1108704832 * t^4 + 1490844112 * t^3 + 1288336604 * t^2 + 649262519 * t + 145384062)*y + (-(262144 * t^9) - 4636672 * t^8 - 36433920 * t^7 - 166926336 * t^6 - 491414784 * t^5 - 963957056 * t^4 - 1259913712 * t^3 - 1058012588 * t^2 - 517961589 * t - 112628665)*z
  have p15 : 0 < r15 := fifteenEven_r15 t y z ht hyz.1 hyz.2

  have e0 : rZ = ((1 : ℤ) : ℝ) * rY + r0 := by
    dsimp only [rZ,rY,r0,t]
    push_cast
    ring

  have e1 : rY = ((2 * (k:ℤ) + 3 : ℤ) : ℝ) * r0 + r1 := by
    dsimp only [rY,r0,r1,t]
    push_cast
    ring

  have e2 : r0 = ((2 : ℤ) : ℝ) * r1 + r2 := by
    dsimp only [r0,r1,r2,t]
    push_cast
    ring

  have e3 : r1 = ((2 * (k:ℤ) + 3 : ℤ) : ℝ) * r2 + r3 := by
    dsimp only [r1,r2,r3,t]
    push_cast
    ring

  have e4 : r2 = ((1 : ℤ) : ℝ) * r3 + r4 := by
    dsimp only [r2,r3,r4,t]
    push_cast
    ring

  have e5 : r3 = ((1 : ℤ) : ℝ) * r4 + r5 := by
    dsimp only [r3,r4,r5,t]
    push_cast
    ring

  have e6 : r4 = ((2 * (k:ℤ) + 3 : ℤ) : ℝ) * r5 + r6 := by
    dsimp only [r4,r5,r6,t]
    push_cast
    ring

  have e7 : r5 = ((2 : ℤ) : ℝ) * r6 + r7 := by
    dsimp only [r5,r6,r7,t]
    push_cast
    ring

  have e8 : r6 = ((2 * (k:ℤ) + 3 : ℤ) : ℝ) * r7 + r8 := by
    dsimp only [r6,r7,r8,t]
    push_cast
    ring

  have e9 : r7 = ((2 : ℤ) : ℝ) * r8 + r9 := by
    dsimp only [r7,r8,r9,t]
    push_cast
    ring

  have e10 : r8 = ((32 * (k:ℤ)^3 + 192 * (k:ℤ)^2 + 386 * (k:ℤ) + 259 : ℤ) : ℝ) * r9 + r10 := by
    dsimp only [r8,r9,r10,t]
    push_cast
    ring

  have e11 : r9 = ((1 : ℤ) : ℝ) * r10 + r11 := by
    dsimp only [r9,r10,r11,t]
    push_cast
    ring

  have e12 : r10 = ((1 : ℤ) : ℝ) * r11 + r12 := by
    dsimp only [r10,r11,r12,t]
    push_cast
    ring

  have e13 : r11 = (((k:ℤ) + 1 : ℤ) : ℝ) * r12 + r13 := by
    dsimp only [r11,r12,r13,t]
    push_cast
    ring

  have e14 : r12 = ((2 : ℤ) : ℝ) * r13 + r14 := by
    dsimp only [r12,r13,r14,t]
    push_cast
    ring

  have e15 : r13 = ((8 * (k:ℤ) + 15 : ℤ) : ℝ) * r14 + r15 := by
    dsimp only [r13,r14,r15,t]
    push_cast
    ring

  have lt0 : r0 < rY :=
    previous_gt_remainder _ e1 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p0 p1

  obtain ⟨_, h1⟩ :=
    digit_step f 0 _ _ _ _ h0 py p0 lt0 e0

  have lt1 : r1 < r0 :=
    previous_gt_remainder _ e2 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p1 p2

  obtain ⟨_, h2⟩ :=
    digit_step f 1 _ _ _ _ h1 p0 p1 lt1 e1

  have lt2 : r2 < r1 :=
    previous_gt_remainder _ e3 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p2 p3

  obtain ⟨_, h3⟩ :=
    digit_step f 2 _ _ _ _ h2 p1 p2 lt2 e2

  have lt3 : r3 < r2 :=
    previous_gt_remainder _ e4 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p3 p4

  obtain ⟨_, h4⟩ :=
    digit_step f 3 _ _ _ _ h3 p2 p3 lt3 e3

  have lt4 : r4 < r3 :=
    previous_gt_remainder _ e5 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p4 p5

  obtain ⟨_, h5⟩ :=
    digit_step f 4 _ _ _ _ h4 p3 p4 lt4 e4

  have lt5 : r5 < r4 :=
    previous_gt_remainder _ e6 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p5 p6

  obtain ⟨_, h6⟩ :=
    digit_step f 5 _ _ _ _ h5 p4 p5 lt5 e5

  have lt6 : r6 < r5 :=
    previous_gt_remainder _ e7 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p6 p7

  obtain ⟨_, h7⟩ :=
    digit_step f 6 _ _ _ _ h6 p5 p6 lt6 e6

  have lt7 : r7 < r6 :=
    previous_gt_remainder _ e8 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p7 p8

  obtain ⟨_, h8⟩ :=
    digit_step f 7 _ _ _ _ h7 p6 p7 lt7 e7

  have lt8 : r8 < r7 :=
    previous_gt_remainder _ e9 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p8 p9

  obtain ⟨_, h9⟩ :=
    digit_step f 8 _ _ _ _ h8 p7 p8 lt8 e8

  have lt9 : r9 < r8 :=
    previous_gt_remainder _ e10 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p9 p10

  obtain ⟨_, h10⟩ :=
    digit_step f 9 _ _ _ _ h9 p8 p9 lt9 e9

  have lt10 : r10 < r9 :=
    previous_gt_remainder _ e11 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p10 p11

  obtain ⟨_, h11⟩ :=
    digit_step f 10 _ _ _ _ h10 p9 p10 lt10 e10

  have lt11 : r11 < r10 :=
    previous_gt_remainder _ e12 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p11 p12

  obtain ⟨_, h12⟩ :=
    digit_step f 11 _ _ _ _ h11 p10 p11 lt11 e11

  have lt12 : r12 < r11 :=
    previous_gt_remainder _ e13 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p12 p13

  obtain ⟨_, h13⟩ :=
    digit_step f 12 _ _ _ _ h12 p11 p12 lt12 e12

  have lt13 : r13 < r12 :=
    previous_gt_remainder _ e14 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p13 p14

  obtain ⟨_, h14⟩ :=
    digit_step f 13 _ _ _ _ h13 p12 p13 lt13 e13

  have lt14 : r14 < r13 :=
    previous_gt_remainder _ e15 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p14 p15

  obtain ⟨_, h15⟩ :=
    digit_step f 14 _ _ _ _ h14 p13 p14 lt14 e14

  have pdiff : 0 < r14 - r15 := by
    have hp := fifteenEven_diff t y z ht hyz.1 hyz.2
    have eq : r14 - r15 = (-(262144 * t^9) - 4800512 * t^8 - 39055360 * t^7 - 185280512 * t^6 - 564864256 * t^5 - 1147704000 * t^4 - 1554173424 * t^3 - 1352606100 * t^2 - 686532373 * t - 154839899)*y + (262144 * t^9 + 4669440 * t^8 + 36950016 * t^7 + 170481664 * t^6 + 505406208 * t^5 + 998358464 * t^4 + 1314026960 * t^3 + 1111189732 * t^2 + 547808727 * t + 119954078)*z := by
      dsimp only [r14,r15]
      ring
    rw [eq]
    exact hp
  have lt15 : r15 < r14 := sub_pos.mp pdiff

  obtain ⟨hDigit, h16⟩ :=
    digit_step f 15 _ _ _ _ h15 p14 p15 lt15 e15

  exact hDigit


private lemma fifteenOdd_rY (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (1)*y + (0)*z := by
  refine certified_pos _ _ (1) (0) (0) (0)
    (((((((((((((((((((((1099511627776 * t + 54700703481856) * t + 1292613357404160) * t + 19291257926844416) * t + 203928612036935680) * t + 1623096487942553600) * t + 10092238990481555456) * t + 50200396493184040960) * t + 202878504765331865600) * t + 672722004167622656000) * t + 1840237804267766808576) * t + 4160170020097255014400) * t + 7758642741444902912000) * t + 11872134009980846080000) * t + 14759701300437401600000) * t + 14679054338073804798976) * t + 11404853762613759987200) * t + 6671490329676799936000) * t + 2764225456071999840000) * t + 723320560039999800000) * t + 89900100009999899996)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r0 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (-(1))*y + (1)*z := by
  refine certified_pos _ _ (0) (1) (1) (0)
    ((((((((((((((((((((549755813888 * t + 26113401159680) * t + 587585885831168) * t + 8325106908528640) * t + 83265671974092800) * t + 624638568693760000) * t + 3644789778022400000) * t + 16928170678681600000) * t + 63506594398208000000) * t + 194138561576960000000) * t + 485601312768000000000) * t + 993854750720000000000) * t + 1657486704640000000000) * t + 2232791859200000000000) * t + 2394087424000000002048) * t + 1996697600000000025600) * t + 1249024000000000128000) * t + 551552000000000320000) * t + 153360000000000400000) * t + 20200000000000199992)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r1 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (2 * t + 5)*y + (-(2 * t) - 4)*z := by
  refine certified_pos _ _ (2 * t + 5) (0) (0) (2 * t + 4)
    ((((((((((((((((((((274877906944 * t + 12987981103104) * t + 290700566462464) * t + 4096840454635520) * t + 40756662658662400) * t + 304105159661715456) * t + 1764896023731240960) * t + 8152633254189465600) * t + 30418503420870656000) * t + 92480932423926808576) * t + 230055267585255014400) * t + 468250329284902912000) * t + 776603473020846080000) * t + 1040359015637401595904) * t + 1109309442073804739584) * t + 920015362613759628800) * t + 572290329676798784000) * t + 251297456071997760000) * t + 69480560039997799984) * t + 9100100009999099964)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r2 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (-(4 * t) - 11)*y + (4 * t + 9)*z := by
  refine certified_pos _ _ (0) (4 * t + 11) (4 * t + 9) (0)
    (((((((((((((((((((137438953472 * t + 6184752906240) * t + 131425999257600) * t + 1752346656768000) * t + 16428249370329088) * t + 114997730559918080) * t + 622904170302668800) * t + 2669587556466688000) * t + 9176696729106382848) * t + 25490777597489971200) * t + 57354092150194176000) * t + 104279758598307840000) * t + 152073827925196808192) * t + 175468539852390522880) * t + 156666874772480768000) * t + 104443340646402560000) * t + 48957087856004800000) * t + 14398879920004799968) * t + 1999799980001999920)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r3 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (8 * t^2 + 40 * t + 49)*y + (-(8 * t^2) - 36 * t - 40)*z := by
  refine certified_pos _ _ (8 * t^2 + 40 * t + 49) (0) (0) (8 * t^2 + 36 * t + 40)
    (((((((((((((((((((68719476736 * t + 3109556322304) * t + 66443144069120) * t + 890777290932224) * t + 8396701060562944) * t + 59096760886231040) * t + 321841460045414400) * t + 1386759736791138304) * t + 4792590312521334784) * t + 13383972894906777600) * t + 30274443487510528000) * t + 55336782777221103616) * t + 81126624231833317376) * t + 94101533119281112064) * t + 84461182231031436800) * t + 56602791379178944000) * t + 26671344807968959936) * t + 7885440399974599696) * t + 1100900089991099644)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r4 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (-(8 * t^2) - 44 * t - 60)*y + (8 * t^2 + 40 * t + 49)*z := by
  refine certified_pos _ _ (0) (8 * t^2 + 44 * t + 60) (8 * t^2 + 40 * t + 49) (0)
    (((((((((((((((((((68719476736 * t + 3075196583936) * t + 64982855188480) * t + 861569365835776) * t + 8031548309766144) * t + 55900969673687040) * t + 301062710257254400) * t + 1282827819675549696) * t + 4384106416585048064) * t + 12106804702583193600) * t + 27079648662683648000) * t + 48942975821086736384) * t + 70947203693363490816) * t + 81367006733109410816) * t + 72205692541449331200) * t + 47840549267223616000) * t + 22285743048035839936) * t + 6513439520030199664) * t + 898899890010899564)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r5 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (16 * t^2 + 84 * t + 109)*y + (-(16 * t^2) - 76 * t - 89)*z := by
  refine certified_pos _ _ (16 * t^2 + 84 * t + 109) (0) (0) (16 * t^2 + 76 * t + 89)
    ((((((((((((((((((34359738368 * t + 1460288880640) * t + 29207925096448) * t + 365152750796800) * t + 3195791212544000) * t + 20778749788160000) * t + 103931917115588608) * t + 408483895936286720) * t + 1277168192323584000) * t + 3194794824826880000) * t + 6393806956134367232) * t + 10179420538469826560) * t + 12734526386171701248) * t + 12255489689582105600) * t + 8762242111955328000) * t + 4385601759933119872) * t + 1372000879944399360) * t + 202000199980199208)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r6 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (-(32 * t^3) - 240 * t^2 - 598 * t - 496)*y + (32 * t^3 + 224 * t^2 + 522 * t + 405)*z := by
  refine certified_pos _ _ (0) (32 * t^3 + 240 * t^2 + 598 * t + 496) (32 * t^3 + 224 * t^2 + 522 * t + 405) (0)
    ((((((((((((((((((17179869184 * t + 725849473024) * t + 14432163856384) * t + 179354881490944) * t + 1560305247191040) * t + 10083876873437184) * t + 50132359340621824) * t + 195834448192733184) * t + 608542283635097600) * t + 1512855451107393536) * t + 3008906919609614336) * t + 4760468767140782080) * t + 5917921809258394624) * t + 5659249559210252800) * t + 4020377299536063744) * t + 1999334248414558144) * t + 621435600292195520) * t + 90899090090096396)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r7 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (64 * t^3 + 496 * t^2 + 1280 * t + 1101)*y + (-(64 * t^3) - 464 * t^2 - 1120 * t - 899)*z := by
  refine certified_pos _ _ (64 * t^3 + 496 * t^2 + 1280 * t + 1101) (0) (0) (64 * t^3 + 464 * t^2 + 1120 * t + 899)
    (((((((((((((((((8589934592 * t + 343597383680) * t + 6442987814912) * t + 75180718161920) * t + 610996041285632) * t + 3667198434344960) * t + 16814999550820352) * t + 60083625053388800) * t + 169083922612092928) * t + 375993116915138560) * t + 658483004188262400) * t + 898682767654912000) * t + 936990571161600000) * t + 721487512883199488) * t + 386933263103996160) * t + 129129679359990400) * t + 20202019799992000)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r8 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (-(128 * t^4) - 1280 * t^3 - 4784 * t^2 - 7920 * t - 4900)*y + (128 * t^4 + 1216 * t^3 + 4320 * t^2 + 6800 * t + 4001)*z := by
  refine certified_pos _ _ (0) (128 * t^4 + 1280 * t^3 + 4784 * t^2 + 7920 * t + 4900) (128 * t^4 + 1216 * t^3 + 4320 * t^2 + 6800 * t + 4001) (0)
    (((((((((((((((((4294967296 * t + 171798691840) * t + 3221493907456) * t + 37590291972096) * t + 305495839604736) * t + 1833566501601280) * t + 8407199882674176) * t + 30039938197356544) * t + 84533526828744704) * t + 187968443572535296) * t + 329171215077908480) * t + 449209596315546624) * t + 468312248797451776) * t + 360560721795254016) * t + 193341837278523584) * t + 64512843252141120) * t + 10091010890064396)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r9 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (256 * t^4 + 2624 * t^3 + 10064 * t^2 + 17120 * t + 10901)*y + (-(256 * t^4) - 2496 * t^3 - 9104 * t^2 - 14720 * t - 8901)*z := by
  refine certified_pos _ _ (256 * t^4 + 2624 * t^3 + 10064 * t^2 + 17120 * t + 10901) (0) (0) (256 * t^4 + 2496 * t^3 + 9104 * t^2 + 14720 * t + 8901)
    ((((((((((((((134217728 * t + 4362076160) * t + 65431142400) * t + 599785472000) * t + 3748658675712) * t + 16868954603520) * t + 56229770067968) * t + 140574032445440) * t + 263575023818752) * t + 366073566692352) * t + 366069292651520) * t + 249588546803328) * t + 103992855472640) * t + 19998019720792)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r10 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (-(8192 * t^7) - 145408 * t^6 - 1105920 * t^5 - 4672000 * t^4 - 11839936 * t^3 - 17999520 * t^2 - 15198802 * t - 5499004)*y + (8192 * t^7 + 141312 * t^6 + 1044480 * t^5 + 4287744 * t^4 + 10557440 * t^3 + 15590416 * t^2 + 12784082 * t + 4490105)*z := by
  refine certified_pos _ _ (0) (8192 * t^7 + 145408 * t^6 + 1105920 * t^5 + 4672000 * t^4 + 11839936 * t^3 + 17999520 * t^2 + 15198802 * t + 5499004) (8192 * t^7 + 141312 * t^6 + 1044480 * t^5 + 4287744 * t^4 + 10557440 * t^3 + 15590416 * t^2 + 12784082 * t + 4490105) (0)
    ((((((((((((((67108864 * t + 2214592512) * t + 33722204160) * t + 313734987776) * t + 1989698912256) * t + 9083578548224) * t + 30712075337728) * t + 77865013211136) * t + 148033410825216) * t + 208434328692224) * t + 211270999626496) * t + 145985693480256) * t + 61635998268464) * t + 12008870943564)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r11 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (8192 * t^7 + 145408 * t^6 + 1105920 * t^5 + 4672256 * t^4 + 11842560 * t^3 + 18009584 * t^2 + 15215922 * t + 5509905)*y + (-(8192 * t^7) - 141312 * t^6 - 1044480 * t^5 - 4288000 * t^4 - 10559936 * t^3 - 15599520 * t^2 - 12798802 * t - 4499006)*z := by
  refine certified_pos _ _ (8192 * t^7 + 145408 * t^6 + 1105920 * t^5 + 4672256 * t^4 + 11842560 * t^3 + 18009584 * t^2 + 15215922 * t + 5509905) (0) (0) (8192 * t^7 + 141312 * t^6 + 1044480 * t^5 + 4288000 * t^4 + 10559936 * t^3 + 15599520 * t^2 + 12798802 * t + 4499006)
    ((((((((((((((67108864 * t + 2147483648) * t + 31708938240) * t + 286050484224) * t + 1758959763456) * t + 7785376055296) * t + 25517694599168) * t + 62709016940544) * t + 115541595790336) * t + 157639166322176) * t + 154798113846016) * t + 103602584603584) * t + 42356633341104) * t + 7989068864356)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r12 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (-(16384 * t^7) - 290816 * t^6 - 2211840 * t^5 - 9344256 * t^4 - 23682496 * t^3 - 36009104 * t^2 - 30414724 * t - 11008909)*y + (16384 * t^7 + 282624 * t^6 + 2088960 * t^5 + 8575744 * t^4 + 21117376 * t^3 + 31189936 * t^2 + 25582884 * t + 8989111)*z := by
  refine certified_pos _ _ (0) (16384 * t^7 + 290816 * t^6 + 2211840 * t^5 + 9344256 * t^4 + 23682496 * t^3 + 36009104 * t^2 + 30414724 * t + 11008909) (16384 * t^7 + 282624 * t^6 + 2088960 * t^5 + 8575744 * t^4 + 21117376 * t^3 + 31189936 * t^2 + 25582884 * t + 8989111) (0)
    (((((((((((((67108864 * t + 2013265920) * t + 27684503552) * t + 230739148800) * t + 1298202492928) * t + 5194380607488) * t + 15155993976832) * t + 32491797831680) * t + 50795090688000) * t + 56472706560512) * t + 42382840003840) * t + 19279140809568) * t + 4019722007920)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r13 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (16384 * t^8 + 315392 * t^7 + 2648064 * t^6 + 12662016 * t^5 + 37699008 * t^4 + 71534160 * t^3 + 84433412 * t^2 + 56639555 * t + 16518814)*y + (-(16384 * t^8) - 307200 * t^7 - 2512896 * t^6 - 11709184 * t^5 - 33981120 * t^4 - 62867248 * t^3 - 72372340 * t^2 - 47370797 * t - 13488117)*z := by
  refine certified_pos _ _ (16384 * t^8 + 315392 * t^7 + 2648064 * t^6 + 12662016 * t^5 + 37699008 * t^4 + 71534160 * t^3 + 84433412 * t^2 + 56639555 * t + 16518814) (0) (0) (16384 * t^8 + 307200 * t^7 + 2512896 * t^6 + 11709184 * t^5 + 33981120 * t^4 + 62867248 * t^3 + 72372340 * t^2 + 47370797 * t + 13488117)
    (((((((((((((67108864 * t + 2011168768) * t + 27626831872) * t + 230018121728) * t + 1292792692736) * t + 5167315165184) * t + 15061186138112) * t + 32254529504256) * t + 50370867314688) * t + 55941671290368) * t + 41939618216992) * t + 19057162558592) * t + 3969186872276)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r14 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (-(16384 * t^8) - 331776 * t^7 - 2938880 * t^6 - 14873856 * t^5 - 47043264 * t^4 - 95216656 * t^3 - 120442516 * t^2 - 87054279 * t - 27527723)*y + (16384 * t^8 + 323584 * t^7 + 2795520 * t^6 + 13798144 * t^5 + 42556864 * t^4 + 83984624 * t^3 + 103562276 * t^2 + 72953681 * t + 22477228)*z := by
  refine certified_pos _ _ (0) (16384 * t^8 + 331776 * t^7 + 2938880 * t^6 + 14873856 * t^5 + 47043264 * t^4 + 95216656 * t^3 + 120442516 * t^2 + 87054279 * t + 27527723) (16384 * t^8 + 323584 * t^7 + 2795520 * t^6 + 13798144 * t^5 + 42556864 * t^4 + 83984624 * t^3 + 103562276 * t^2 + 72953681 * t + 22477228) (0)
    ((((((((((((2097152 * t + 57671680) * t + 721027072) * t + 5409538048) * t + 27060461568) * t + 94766551040) * t + 237073357824) * t + 423649932288) * t + 529960058880) * t + 441967340832) * t + 221146168160) * t + 50295080196)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_r15 (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (524288 * t^9 + 11911168 * t^8 + 120238080 * t^7 + 707844096 * t^6 + 2678207232 * t^5 + 6754006592 * t^4 + 11352593840 * t^3 + 12264686588 * t^2 + 7727760453 * t + 2163681208)*y + (-(524288 * t^9) - 11649024 * t^8 - 115003392 * t^7 - 662104064 * t^6 - 2449784064 * t^5 - 6040924480 * t^4 - 9927660752 * t^3 - 10484747660 * t^2 - 6457029211 * t - 1766711901)*z := by
  refine certified_pos _ _ (524288 * t^9 + 11911168 * t^8 + 120238080 * t^7 + 707844096 * t^6 + 2678207232 * t^5 + 6754006592 * t^4 + 11352593840 * t^3 + 12264686588 * t^2 + 7727760453 * t + 2163681208) (0) (0) (524288 * t^9 + 11649024 * t^8 + 115003392 * t^7 + 662104064 * t^6 + 2449784064 * t^5 + 6040924480 * t^4 + 9927660752 * t^3 + 10484747660 * t^2 + 6457029211 * t + 1766711901)
    ((((((((((((2097152 * t + 55574528) * t + 664403968) * t + 4725735424) * t + 22192578560) * t + 72129409024) * t + 165180800000) * t + 265664704512) * t + 292664965632) * t + 208747223008) * t + 85672641344) * t + 14967527564)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_diff (t y z : ℝ) (ht : 0 ≤ t)
    (hy : |y-denom (10 + 4*t)| ≤ 4) (hz : |z-numer (10 + 4*t)| ≤ 4) :
    0 < (-(524288 * t^9) - 11927552 * t^8 - 120569856 * t^7 - 710782976 * t^6 - 2693081088 * t^5 - 6801049856 * t^4 - 11447810496 * t^3 - 12385129104 * t^2 - 7814814732 * t - 2191208931)*y + (524288 * t^9 + 11665408 * t^8 + 115326976 * t^7 + 664899584 * t^6 + 2463582208 * t^5 + 6083481344 * t^4 + 10011645376 * t^3 + 10588309936 * t^2 + 6529982892 * t + 1789189129)*z := by
  refine certified_pos _ _ (0) (524288 * t^9 + 11927552 * t^8 + 120569856 * t^7 + 710782976 * t^6 + 2693081088 * t^5 + 6801049856 * t^4 + 11447810496 * t^3 + 12385129104 * t^2 + 7814814732 * t + 2191208931) (524288 * t^9 + 11665408 * t^8 + 115326976 * t^7 + 664899584 * t^6 + 2463582208 * t^5 + 6083481344 * t^4 + 10011645376 * t^3 + 10588309936 * t^2 + 6529982892 * t + 1789189129) (0)
    (((((((((((2097152 * t + 48234496) * t + 495321088) * t + 2985951232) * t + 11677556736) * t + 30868627456) * t + 55625779200) * t + 67053056512) * t + 51224643840) * t + 21995209504) * t + 3884407760)) y z _ _ hy hz (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  unfold denom numer
  ring


private lemma fifteenOdd_result (k : ℕ) :
    (complete (value (2*(5 + 2*k))) 15).map Int.floor = some (32 * (k:ℤ) + 78) := by
  let t : ℝ := k
  let y : ℝ := theta true (2*(5 + 2*k)) * (↑(2*(5 + 2*k)):ℝ)^20
  let z : ℝ := theta false (2*(5 + 2*k)) * (↑(2*(5 + 2*k)):ℝ)^20
  let f := value (2*(5 + 2*k))
  have ht : 0 ≤ t := by positivity
  have hyz : |y-denom (10 + 4*t)| ≤ 4 ∧ |z-numer (10 + 4*t)| ≤ 4 := by
    have h := scaled_bounds (2*(5 + 2*k)) (by omega)
    simpa [y,z,t,Nat.cast_add,Nat.cast_mul,add_mul,mul_add,mul_assoc,←mul_assoc] using h
  let rY : ℝ := y
  let rZ : ℝ := z
  have py : 0 < rY := by simpa [rY] using fifteenOdd_rY t y z ht hyz.1 hyz.2
  have h0 : complete f 0 = some (rZ/rY) := by
    change some (theta false (2*(5 + 2*k)) / theta true (2*(5 + 2*k))) = _
    dsimp only [rY,rZ,y,z]
    rw [mul_div_mul_right _ _ (by positivity : (↑(2*(5 + 2*k)):ℝ)^20 ≠ 0)]


  let r0 : ℝ := (-(1))*y + (1)*z
  have p0 : 0 < r0 := fifteenOdd_r0 t y z ht hyz.1 hyz.2

  let r1 : ℝ := (2 * t + 5)*y + (-(2 * t) - 4)*z
  have p1 : 0 < r1 := fifteenOdd_r1 t y z ht hyz.1 hyz.2

  let r2 : ℝ := (-(4 * t) - 11)*y + (4 * t + 9)*z
  have p2 : 0 < r2 := fifteenOdd_r2 t y z ht hyz.1 hyz.2

  let r3 : ℝ := (8 * t^2 + 40 * t + 49)*y + (-(8 * t^2) - 36 * t - 40)*z
  have p3 : 0 < r3 := fifteenOdd_r3 t y z ht hyz.1 hyz.2

  let r4 : ℝ := (-(8 * t^2) - 44 * t - 60)*y + (8 * t^2 + 40 * t + 49)*z
  have p4 : 0 < r4 := fifteenOdd_r4 t y z ht hyz.1 hyz.2

  let r5 : ℝ := (16 * t^2 + 84 * t + 109)*y + (-(16 * t^2) - 76 * t - 89)*z
  have p5 : 0 < r5 := fifteenOdd_r5 t y z ht hyz.1 hyz.2

  let r6 : ℝ := (-(32 * t^3) - 240 * t^2 - 598 * t - 496)*y + (32 * t^3 + 224 * t^2 + 522 * t + 405)*z
  have p6 : 0 < r6 := fifteenOdd_r6 t y z ht hyz.1 hyz.2

  let r7 : ℝ := (64 * t^3 + 496 * t^2 + 1280 * t + 1101)*y + (-(64 * t^3) - 464 * t^2 - 1120 * t - 899)*z
  have p7 : 0 < r7 := fifteenOdd_r7 t y z ht hyz.1 hyz.2

  let r8 : ℝ := (-(128 * t^4) - 1280 * t^3 - 4784 * t^2 - 7920 * t - 4900)*y + (128 * t^4 + 1216 * t^3 + 4320 * t^2 + 6800 * t + 4001)*z
  have p8 : 0 < r8 := fifteenOdd_r8 t y z ht hyz.1 hyz.2

  let r9 : ℝ := (256 * t^4 + 2624 * t^3 + 10064 * t^2 + 17120 * t + 10901)*y + (-(256 * t^4) - 2496 * t^3 - 9104 * t^2 - 14720 * t - 8901)*z
  have p9 : 0 < r9 := fifteenOdd_r9 t y z ht hyz.1 hyz.2

  let r10 : ℝ := (-(8192 * t^7) - 145408 * t^6 - 1105920 * t^5 - 4672000 * t^4 - 11839936 * t^3 - 17999520 * t^2 - 15198802 * t - 5499004)*y + (8192 * t^7 + 141312 * t^6 + 1044480 * t^5 + 4287744 * t^4 + 10557440 * t^3 + 15590416 * t^2 + 12784082 * t + 4490105)*z
  have p10 : 0 < r10 := fifteenOdd_r10 t y z ht hyz.1 hyz.2

  let r11 : ℝ := (8192 * t^7 + 145408 * t^6 + 1105920 * t^5 + 4672256 * t^4 + 11842560 * t^3 + 18009584 * t^2 + 15215922 * t + 5509905)*y + (-(8192 * t^7) - 141312 * t^6 - 1044480 * t^5 - 4288000 * t^4 - 10559936 * t^3 - 15599520 * t^2 - 12798802 * t - 4499006)*z
  have p11 : 0 < r11 := fifteenOdd_r11 t y z ht hyz.1 hyz.2

  let r12 : ℝ := (-(16384 * t^7) - 290816 * t^6 - 2211840 * t^5 - 9344256 * t^4 - 23682496 * t^3 - 36009104 * t^2 - 30414724 * t - 11008909)*y + (16384 * t^7 + 282624 * t^6 + 2088960 * t^5 + 8575744 * t^4 + 21117376 * t^3 + 31189936 * t^2 + 25582884 * t + 8989111)*z
  have p12 : 0 < r12 := fifteenOdd_r12 t y z ht hyz.1 hyz.2

  let r13 : ℝ := (16384 * t^8 + 315392 * t^7 + 2648064 * t^6 + 12662016 * t^5 + 37699008 * t^4 + 71534160 * t^3 + 84433412 * t^2 + 56639555 * t + 16518814)*y + (-(16384 * t^8) - 307200 * t^7 - 2512896 * t^6 - 11709184 * t^5 - 33981120 * t^4 - 62867248 * t^3 - 72372340 * t^2 - 47370797 * t - 13488117)*z
  have p13 : 0 < r13 := fifteenOdd_r13 t y z ht hyz.1 hyz.2

  let r14 : ℝ := (-(16384 * t^8) - 331776 * t^7 - 2938880 * t^6 - 14873856 * t^5 - 47043264 * t^4 - 95216656 * t^3 - 120442516 * t^2 - 87054279 * t - 27527723)*y + (16384 * t^8 + 323584 * t^7 + 2795520 * t^6 + 13798144 * t^5 + 42556864 * t^4 + 83984624 * t^3 + 103562276 * t^2 + 72953681 * t + 22477228)*z
  have p14 : 0 < r14 := fifteenOdd_r14 t y z ht hyz.1 hyz.2

  let r15 : ℝ := (524288 * t^9 + 11911168 * t^8 + 120238080 * t^7 + 707844096 * t^6 + 2678207232 * t^5 + 6754006592 * t^4 + 11352593840 * t^3 + 12264686588 * t^2 + 7727760453 * t + 2163681208)*y + (-(524288 * t^9) - 11649024 * t^8 - 115003392 * t^7 - 662104064 * t^6 - 2449784064 * t^5 - 6040924480 * t^4 - 9927660752 * t^3 - 10484747660 * t^2 - 6457029211 * t - 1766711901)*z
  have p15 : 0 < r15 := fifteenOdd_r15 t y z ht hyz.1 hyz.2

  have e0 : rZ = ((1 : ℤ) : ℝ) * rY + r0 := by
    dsimp only [rZ,rY,r0,t]
    push_cast
    ring

  have e1 : rY = ((2 * (k:ℤ) + 4 : ℤ) : ℝ) * r0 + r1 := by
    dsimp only [rY,r0,r1,t]
    push_cast
    ring

  have e2 : r0 = ((2 : ℤ) : ℝ) * r1 + r2 := by
    dsimp only [r0,r1,r2,t]
    push_cast
    ring

  have e3 : r1 = ((2 * (k:ℤ) + 4 : ℤ) : ℝ) * r2 + r3 := by
    dsimp only [r1,r2,r3,t]
    push_cast
    ring

  have e4 : r2 = ((1 : ℤ) : ℝ) * r3 + r4 := by
    dsimp only [r2,r3,r4,t]
    push_cast
    ring

  have e5 : r3 = ((1 : ℤ) : ℝ) * r4 + r5 := by
    dsimp only [r3,r4,r5,t]
    push_cast
    ring

  have e6 : r4 = ((2 * (k:ℤ) + 4 : ℤ) : ℝ) * r5 + r6 := by
    dsimp only [r4,r5,r6,t]
    push_cast
    ring

  have e7 : r5 = ((2 : ℤ) : ℝ) * r6 + r7 := by
    dsimp only [r5,r6,r7,t]
    push_cast
    ring

  have e8 : r6 = ((2 * (k:ℤ) + 4 : ℤ) : ℝ) * r7 + r8 := by
    dsimp only [r6,r7,r8,t]
    push_cast
    ring

  have e9 : r7 = ((2 : ℤ) : ℝ) * r8 + r9 := by
    dsimp only [r7,r8,r9,t]
    push_cast
    ring

  have e10 : r8 = ((32 * (k:ℤ)^3 + 240 * (k:ℤ)^2 + 602 * (k:ℤ) + 504 : ℤ) : ℝ) * r9 + r10 := by
    dsimp only [r8,r9,r10,t]
    push_cast
    ring

  have e11 : r9 = ((1 : ℤ) : ℝ) * r10 + r11 := by
    dsimp only [r9,r10,r11,t]
    push_cast
    ring

  have e12 : r10 = ((1 : ℤ) : ℝ) * r11 + r12 := by
    dsimp only [r10,r11,r12,t]
    push_cast
    ring

  have e13 : r11 = (((k:ℤ) + 1 : ℤ) : ℝ) * r12 + r13 := by
    dsimp only [r11,r12,r13,t]
    push_cast
    ring

  have e14 : r12 = ((1 : ℤ) : ℝ) * r13 + r14 := by
    dsimp only [r12,r13,r14,t]
    push_cast
    ring

  have e15 : r13 = ((32 * (k:ℤ) + 78 : ℤ) : ℝ) * r14 + r15 := by
    dsimp only [r13,r14,r15,t]
    push_cast
    ring

  have lt0 : r0 < rY :=
    previous_gt_remainder _ e1 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p0 p1

  obtain ⟨_, h1⟩ :=
    digit_step f 0 _ _ _ _ h0 py p0 lt0 e0

  have lt1 : r1 < r0 :=
    previous_gt_remainder _ e2 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p1 p2

  obtain ⟨_, h2⟩ :=
    digit_step f 1 _ _ _ _ h1 p0 p1 lt1 e1

  have lt2 : r2 < r1 :=
    previous_gt_remainder _ e3 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p2 p3

  obtain ⟨_, h3⟩ :=
    digit_step f 2 _ _ _ _ h2 p1 p2 lt2 e2

  have lt3 : r3 < r2 :=
    previous_gt_remainder _ e4 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p3 p4

  obtain ⟨_, h4⟩ :=
    digit_step f 3 _ _ _ _ h3 p2 p3 lt3 e3

  have lt4 : r4 < r3 :=
    previous_gt_remainder _ e5 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p4 p5

  obtain ⟨_, h5⟩ :=
    digit_step f 4 _ _ _ _ h4 p3 p4 lt4 e4

  have lt5 : r5 < r4 :=
    previous_gt_remainder _ e6 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p5 p6

  obtain ⟨_, h6⟩ :=
    digit_step f 5 _ _ _ _ h5 p4 p5 lt5 e5

  have lt6 : r6 < r5 :=
    previous_gt_remainder _ e7 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p6 p7

  obtain ⟨_, h7⟩ :=
    digit_step f 6 _ _ _ _ h6 p5 p6 lt6 e6

  have lt7 : r7 < r6 :=
    previous_gt_remainder _ e8 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p7 p8

  obtain ⟨_, h8⟩ :=
    digit_step f 7 _ _ _ _ h7 p6 p7 lt7 e7

  have lt8 : r8 < r7 :=
    previous_gt_remainder _ e9 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p8 p9

  obtain ⟨_, h9⟩ :=
    digit_step f 8 _ _ _ _ h8 p7 p8 lt8 e8

  have lt9 : r9 < r8 :=
    previous_gt_remainder _ e10 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p9 p10

  obtain ⟨_, h10⟩ :=
    digit_step f 9 _ _ _ _ h9 p8 p9 lt9 e9

  have lt10 : r10 < r9 :=
    previous_gt_remainder _ e11 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p10 p11

  obtain ⟨_, h11⟩ :=
    digit_step f 10 _ _ _ _ h10 p9 p10 lt10 e10

  have lt11 : r11 < r10 :=
    previous_gt_remainder _ e12 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p11 p12

  obtain ⟨_, h12⟩ :=
    digit_step f 11 _ _ _ _ h11 p10 p11 lt11 e11

  have lt12 : r12 < r11 :=
    previous_gt_remainder _ e13 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p12 p13

  obtain ⟨_, h13⟩ :=
    digit_step f 12 _ _ _ _ h12 p11 p12 lt12 e12

  have lt13 : r13 < r12 :=
    previous_gt_remainder _ e14 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p13 p14

  obtain ⟨_, h14⟩ :=
    digit_step f 13 _ _ _ _ h13 p12 p13 lt13 e13

  have lt14 : r14 < r13 :=
    previous_gt_remainder _ e15 (by
      have hk1 : (0 : ℤ) ≤ k := by positivity
      have hk2 : (0 : ℤ) ≤ (k:ℤ)^2 := by positivity
      have hk3 : (0 : ℤ) ≤ (k:ℤ)^3 := by positivity
      linarith only [hk1,hk2,hk3]) p14 p15

  obtain ⟨_, h15⟩ :=
    digit_step f 14 _ _ _ _ h14 p13 p14 lt14 e14

  have pdiff : 0 < r14 - r15 := by
    have hp := fifteenOdd_diff t y z ht hyz.1 hyz.2
    have eq : r14 - r15 = (-(524288 * t^9) - 11927552 * t^8 - 120569856 * t^7 - 710782976 * t^6 - 2693081088 * t^5 - 6801049856 * t^4 - 11447810496 * t^3 - 12385129104 * t^2 - 7814814732 * t - 2191208931)*y + (524288 * t^9 + 11665408 * t^8 + 115326976 * t^7 + 664899584 * t^6 + 2463582208 * t^5 + 6083481344 * t^4 + 10011645376 * t^3 + 10588309936 * t^2 + 6529982892 * t + 1789189129)*z := by
      dsimp only [r14,r15]
      ring
    rw [eq]
    exact hp
  have lt15 : r15 < r14 := sub_pos.mp pdiff

  obtain ⟨hDigit, h16⟩ :=
    digit_step f 15 _ _ _ _ h15 p14 p15 lt15 e15

  exact hDigit



/-- Bala's 10th-denominator formula, with the integer part at index zero. -/
theorem tenth_denominator (m : ℕ) (hm : 2 ≤ m) :
    (complete (value (2*m)) 10).map Int.floor = some (4*(m:ℤ)^3+m-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = 2 + k := ⟨m-2, by omega⟩
  convert ten_result k using 2 <;> push_cast <;> ring

/-- Bala's two constituent polynomials for the 15th denominator. -/
theorem fifteenth_denominator (m : ℕ) (hm : 4 ≤ m) :
    (complete (value (2*m)) 15).map Int.floor =
      some (if Even m then 4*(m:ℤ)-1 else 16*(m:ℤ)-2) := by
  by_cases h : Even m
  · obtain ⟨k,rfl⟩ : ∃ k, m = 4 + 2*k := ⟨(m-4)/2, by
      have := Nat.even_iff.mp h
      omega⟩
    rw [if_pos h]
    convert fifteenEven_result k using 2 <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, m = 5 + 2*k := ⟨(m-5)/2, by
      have := Nat.even_iff.not.mp h
      omega⟩
    rw [if_neg h]
    convert fifteenOdd_result k using 2 <;> push_cast <;> ring

end A080054
