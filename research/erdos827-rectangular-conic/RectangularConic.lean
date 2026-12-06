import FormalConjectures.ErdosProblems.«827»

/-!
# Rectangular conics and distinct circumradii

This proves the thirteen-point conic case proposed in
lefttosolve2/open-math-agents#177888 for Erdős 827. The points are in
general position and no two are symmetric about the centre of the conic.
The result supplies the first hypothesis of that split.

Credit: @czm111111. Formalized with Codex.
-/


namespace OMA.RectangularHyperbola

/-- Four times the squared circumradius on the hyperbola (t, 1/t),
    in terms of the squared parameters. -/
noncomputable def radiusExpr (x y z : ℝ) : ℝ :=
  x * y * z + x + y + z + 1 / x + 1 / y + 1 / z + 1 / (x * y * z)

theorem radiusExpr_rotate (x y z : ℝ) :
    radiusExpr x y z = radiusExpr y z x := by
  unfold radiusExpr
  rw [show x * y * z = y * z * x by ring]
  ring

theorem radiusExpr_swap (x y z : ℝ) :
    radiusExpr x y z = radiusExpr y x z := by
  unfold radiusExpr
  rw [mul_comm x y]
  ring

theorem radiusExpr_strict {x x' y z : ℝ}
    (hx : 0 < x) (hxx : x < x') (hy : 0 < y) (hz : 0 < z)
    (hxy : 1 ≤ x * y) (hxz : 1 ≤ x * z) :
    radiusExpr x y z < radiusExpr x' y z := by
  have hx' : 0 < x' := hx.trans hxx
  have hxy' : 1 < x' * y := hxy.trans_lt (mul_lt_mul_of_pos_right hxx hy)
  have hprod : 1 < x * x' * y * z := by
    calc
      1 = 1 * 1 := by norm_num
      _ < (x' * y) * (x * z) := by
        exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hxy' hxz zero_lt_one (by positivity)
      _ = x * x' * y * z := by ring
  have hpos : 0 < 1 - 1 / (x * x' * y * z) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr hprod)
  have formula : radiusExpr x' y z - radiusExpr x y z =
      (1 + y * z) * (x' - x) * (1 - 1 / (x * x' * y * z)) := by
    unfold radiusExpr
    field_simp
    ring
  rw [← sub_pos, formula]
  positivity

theorem radiusExpr_no_double_crossing {x x' b c d e : ℝ}
    (hx : 0 < x) (hxx : x < x') (hb : 0 < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h : radiusExpr x b e = radiusExpr x c d)
    (h' : radiusExpr x' b e = radiusExpr x' c d) : False := by
  have hx' : 0 < x' := hx.trans hxx
  have hc : 0 < c := hb.trans hbc
  have hd : 0 < d := hc.trans hcd
  have he : 0 < e := hd.trans hde
  have expand (t : ℝ) (ht : 0 < t) :
      radiusExpr t b e - radiusExpr t c d =
        (b * e - c * d) * (t - 1 / (b * e * c * d * t)) +
          (b + e + 1 / b + 1 / e - (c + d + 1 / c + 1 / d)) := by
    unfold radiusExpr
    field_simp
    ring
  have hfactor :
      (b * e - c * d) *
        ((x' - 1 / (b * e * c * d * x')) - (x - 1 / (b * e * c * d * x))) = 0 := by
    rw [mul_sub]
    linarith [expand x hx, expand x' hx']
  have hdiv : 1 / (b * e * c * d * x') < 1 / (b * e * c * d * x) := by
    exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hxx (by positivity))
  have hbe : b * e = c * d := by
    have hne : (x' - 1 / (b * e * c * d * x')) - (x - 1 / (b * e * c * d * x)) ≠ 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hne)
  have hs₀ : b + e + 1 / b + 1 / e = c + d + 1 / c + 1 / d := by
    have eq := expand x hx
    rw [h, sub_self, hbe, sub_self, zero_mul, zero_add] at eq
    exact sub_eq_zero.mp eq.symm
  have factor (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      u + v + 1 / u + 1 / v = (u + v) * (1 + 1 / (u * v)) := by
    field_simp
    ring
  rw [factor b e hb he, factor c d hc hd, hbe] at hs₀
  have hsum : b + e = c + d :=
    (mul_right_cancel₀ (show 1 + 1 / (c * d) ≠ 0 by positivity) hs₀)
  have hz : (c - b) * (d - b) = 0 := by nlinarith [congrArg (fun r : ℝ => b * r) hsum]
  exact (ne_of_gt (mul_pos (sub_pos.mpr hbc) (sub_pos.mpr (hbc.trans hcd)))) hz



open Finset

private noncomputable def tripleValues (a b c d e : ℝ) : Fin 10 → ℝ :=
  ![radiusExpr a b c, radiusExpr a b d, radiusExpr a b e, radiusExpr a c d,
    radiusExpr a c e, radiusExpr a d e, radiusExpr b c d, radiusExpr b c e,
    radiusExpr b d e, radiusExpr c d e]

private def crossingPairs : Fin 5 → Fin 10 × Fin 10 :=
  ![(2,3), (2,6), (4,6), (5,6), (5,7)]

set_option maxHeartbeats 1500000 in
private theorem injective_of_crossings (v : Fin 10 → ℝ)
    (h01 : v 0 < v 1) (h12 : v 1 < v 2) (h13 : v 1 < v 3)
    (h24 : v 2 < v 4) (h34 : v 3 < v 4) (h36 : v 3 < v 6)
    (h45 : v 4 < v 5) (h47 : v 4 < v 7) (h58 : v 5 < v 8)
    (h67 : v 6 < v 7) (h78 : v 7 < v 8) (h89 : v 8 < v 9)
    (hcross : ∀ i, v (crossingPairs i).1 ≠ v (crossingPairs i).2) :
    Function.Injective v := by
  intro i j h
  have h23 := hcross 0
  have h26 := hcross 1
  have h46 := hcross 2
  have h56 := hcross 3
  have h57 := hcross 4
  change v 2 ≠ v 3 at h23
  change v 2 ≠ v 6 at h26
  change v 4 ≠ v 6 at h46
  change v 5 ≠ v 6 at h56
  change v 5 ≠ v 7 at h57
  have cases10 (k : Fin 10) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases cases10 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cases10 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | rfl
    | (exfalso; first | exact h23 h | exact h23 h.symm | exact h26 h | exact h26 h.symm | exact h46 h | exact h46 h.symm | exact h56 h | exact h56 h.symm | exact h57 h | exact h57 h.symm)
    | exfalso; linarith only [h, h01, h12, h13, h24, h34, h36, h45, h47, h58, h67, h78, h89]

private theorem monotone_coordinate {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hxy : x < y) (hxa : 1 ≤ x * a) (hxb : 1 ≤ x * b) :
    radiusExpr a b x < radiusExpr a b y := by
  rw [← radiusExpr_rotate x a b, ← radiusExpr_rotate y a b]
  exact radiusExpr_strict hx hxy ha hb hxa hxb

/-- From four fixed magnitudes and six smaller candidates whose pair products with the fixed
    points are at least one, one choice makes all ten radius expressions distinct. -/
theorem exists_distinct_expressions (S : Finset ℝ) (b c d e : ℝ)
    (hb : 1 ≤ b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hS : ∀ a ∈ S, 1 / b ≤ a ∧ a < b) (hcard : 6 ≤ S.card) :
    ∃ a ∈ S, Function.Injective (tripleValues a b c d e) := by
  classical
  have bp : 0 < b := zero_lt_one.trans_le hb
  have cp : 0 < c := bp.trans hbc
  have dp : 0 < d := cp.trans hcd
  have ep : 0 < e := dp.trans hde
  have a_pos (a : ℝ) (ha : a ∈ S) : 0 < a := (by positivity : 0 < 1 / b).trans_le (hS a ha).1
  have a_mul (a : ℝ) (ha : a ∈ S) (r : ℝ) (hr : b ≤ r) : 1 ≤ a * r :=
    calc
      1 ≤ a * b := (div_le_iff₀ bp).mp (hS a ha).1
      _ ≤ a * r := mul_le_mul_of_nonneg_left hr (a_pos a ha).le
  have bb (s t : ℝ) (hs : b ≤ s) (ht : b ≤ t) : 1 ≤ s * t := by
    exact one_le_mul_of_one_le_of_one_le (hb.trans hs) (hb.trans ht)
  have ca (a : ℝ) (ha : a ∈ S) (r : ℝ) (hr : b ≤ r) : 1 ≤ r * a := by
    rw [mul_comm]
    exact a_mul a ha r hr
  let bad (i : Fin 5) := S.filter fun a =>
    (tripleValues a b c d e) (crossingPairs i).1 = (tripleValues a b c d e) (crossingPairs i).2
  have each (i : Fin 5) : (bad i).card ≤ 1 := by
    rw [card_le_one_iff]
    intro x y hx hy
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    have no_lt (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S)
        (es : (tripleValues s b c d e) (crossingPairs i).1 =
              (tripleValues s b c d e) (crossingPairs i).2)
        (et : (tripleValues t b c d e) (crossingPairs i).1 =
              (tripleValues t b c d e) (crossingPairs i).2) (hst : s < t) : False := by
      have sp := a_pos s hs
      have db := hbc.le.trans hcd.le
      have eb := db.trans hde.le
      fin_cases i
      · exact radiusExpr_no_double_crossing sp hst bp hbc hcd hde es et
      · change radiusExpr s b e = radiusExpr b c d at es
        change radiusExpr t b e = radiusExpr b c d at et
        exact (radiusExpr_strict sp hst bp ep (a_mul s hs b le_rfl) (a_mul s hs e eb)).ne
          (es.trans et.symm)
      · change radiusExpr s c e = radiusExpr b c d at es
        change radiusExpr t c e = radiusExpr b c d at et
        exact (radiusExpr_strict sp hst cp ep (a_mul s hs c hbc.le) (a_mul s hs e eb)).ne
          (es.trans et.symm)
      · change radiusExpr s d e = radiusExpr b c d at es
        change radiusExpr t d e = radiusExpr b c d at et
        exact (radiusExpr_strict sp hst dp ep (a_mul s hs d db) (a_mul s hs e eb)).ne
          (es.trans et.symm)
      · change radiusExpr s d e = radiusExpr b c e at es
        change radiusExpr t d e = radiusExpr b c e at et
        exact (radiusExpr_strict sp hst dp ep (a_mul s hs d db) (a_mul s hs e eb)).ne
          (es.trans et.symm)
    exact le_antisymm (le_of_not_gt (no_lt y x hy hx ey ex)) (le_of_not_gt (no_lt x y hx hy ex ey))
  have bad_card : ((univ : Finset (Fin 5)).biUnion bad).card ≤ 5 := by
    calc
      _ ≤ ∑ i : Fin 5, (bad i).card := card_biUnion_le
      _ ≤ ∑ _ : Fin 5, 1 := sum_le_sum fun i _ => each i
      _ = 5 := by decide
  have ns : ¬ S ⊆ (univ : Finset (Fin 5)).biUnion bad := by
    intro ss
    have sb := card_le_card ss
    omega
  obtain ⟨a, ha, ah⟩ := not_subset.mp ns
  refine ⟨a, ha, ?_⟩
  have ap := a_pos a ha
  have ab := (hS a ha).2
  have db := hbc.le.trans hcd.le
  have eb := db.trans hde.le
  have cmono {x y r t : ℝ} (xlt : x < y) (hx : b ≤ x)
      (hrs : r = a ∨ b ≤ r) (htr : b ≤ t) : radiusExpr r t x < radiusExpr r t y := by
    have rp : 0 < r := hrs.elim (fun h => h.symm ▸ ap) (bp.trans_le ·)
    have prod : 1 ≤ x * r := hrs.elim (fun h => h.symm ▸ ca a ha x hx) (bb x r hx ·)
    exact monotone_coordinate rp (bp.trans_le htr) (bp.trans_le hx) xlt prod (bb x t hx htr)
  have fmono {x y r t : ℝ} (xlt : x < y) (hx : b ≤ x)
      (hrs : r = a ∨ b ≤ r) (htr : b ≤ t) : radiusExpr r x t < radiusExpr r y t := by
    rw [radiusExpr_swap r x t, radiusExpr_rotate x r t, radiusExpr_swap r y t, radiusExpr_rotate y r t]
    exact cmono xlt hx hrs htr
  refine injective_of_crossings (tripleValues a b c d e) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact cmono hcd hbc.le (Or.inl rfl) le_rfl
  · exact cmono hde db (Or.inl rfl) le_rfl
  · exact fmono hbc le_rfl (Or.inl rfl) db
  · exact fmono hbc le_rfl (Or.inl rfl) eb
  · exact cmono hde db (Or.inl rfl) hbc.le
  · exact radiusExpr_strict ap ab cp dp (a_mul a ha c hbc.le) (a_mul a ha d db)
  · exact fmono hcd hbc.le (Or.inl rfl) eb
  · exact radiusExpr_strict ap ab cp ep (a_mul a ha c hbc.le) (a_mul a ha e eb)
  · exact radiusExpr_strict ap ab dp ep (a_mul a ha d db) (a_mul a ha e eb)
  · exact cmono hde db (Or.inr le_rfl) hbc.le
  · exact fmono hcd hbc.le (Or.inr le_rfl) eb
  · exact radiusExpr_strict bp hbc dp ep (bb b d le_rfl db) (bb b e le_rfl eb)
  · intro i eq
    exact ah (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨ha, eq⟩⟩)



private theorem four_above {S : Finset ℝ} {a : ℝ}
    (h : 4 ≤ (S.filter (a < ·)).card) :
    ∃ b ∈ S, a < b ∧ 4 ≤ (S.filter (b ≤ ·)).card := by
  classical
  obtain ⟨T, hsub, hcard⟩ := exists_subset_card_eq h
  have hT : T.Nonempty := card_pos.mp (by omega)
  let b := T.min' hT
  have hb := mem_filter.mp (hsub (min'_mem T hT))
  refine ⟨b, hb.1, hb.2, ?_⟩
  have le : T ⊆ S.filter (b ≤ ·) := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp (hsub hx)).1, min'_le T x hx⟩
  exact hcard ▸ card_le_card le

/-- Orient the parameters by a possible reciprocal so four large base points leave at least
    six smaller choices in the interval where every pair product is at least one. -/
private theorem four_and_six (S : Finset ℝ) (hs : ∀ x ∈ S, 0 < x) (hn : 13 ≤ S.card) :
    ∃ T : Finset ℝ, (T = S ∨ T = S.image Inv.inv) ∧ ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T, ∃ e ∈ T,
      1 ≤ b ∧ b < c ∧ c < d ∧ d < e ∧ 6 ≤ (T.filter (fun x => 1 / b ≤ x ∧ x < b)).card := by
  classical
  let U := S.image Inv.inv
  have u_inv : U.image Inv.inv = S := by
    ext x
    simp [U, image_image]
  have u_pos (x : ℝ) (hx : x ∈ U) : 0 < x := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact inv_pos.mpr (hs y hy)
  have uc : U.card = S.card := card_image_of_injective _ inv_injective
  have inv_filter (T : Finset ℝ) (pos : ∀ x ∈ T, 0 < x) {b : ℝ} (hb : 0 < b) :
      (T.filter (· < 1 / b)).image Inv.inv =
        (T.image Inv.inv).filter (b < ·) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hy, yo⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_image_of_mem _ hy, ?_⟩
      have hi := (inv_lt_inv₀ (inv_pos.mpr hb) (pos y hy)).mpr (by simpa [one_div] using yo)
      simpa using hi
    · intro hx
      obtain ⟨hx, lt⟩ := mem_filter.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      refine mem_image_of_mem _ (mem_filter.mpr ⟨hy, ?_⟩)
      have hlt := (inv_lt_inv₀ (inv_pos.mpr (pos y hy)) hb).mpr lt
      simpa [one_div] using hlt
  have initial : 4 ≤ (S.filter (1 < ·)).card ∨ 4 ≤ (U.filter (1 < ·)).card := by
    by_contra! small
    have low := inv_filter S hs (b := 1) zero_lt_one
    have lc := congrArg Finset.card low
    rw [card_image_of_injective _ inv_injective] at lc
    rw [div_one] at lc
    change (S.filter (· < 1)).card = (U.filter (1 < ·)).card at lc
    have one : (S.filter (· = 1)).card ≤ 1 := by
      rw [card_le_one_iff]
      intro x y hx hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have cover : S ⊆ (S.filter (1 < ·)) ∪ (S.filter (· = 1)) ∪ (S.filter (· < 1)) := by
      intro x hx
      rcases lt_trichotomy x 1 with h | h | h
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, h⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h⟩))
    have hsum := (card_le_card cover).trans (card_union_le _ _)
    have hab := card_union_le (S.filter (1 < ·)) (S.filter (· = 1))
    omega
  let C := (S ∪ U).filter fun x =>
    1 ≤ x ∧ (4 ≤ (S.filter (x ≤ ·)).card ∨ 4 ≤ (U.filter (x ≤ ·)).card)
  have hC : C.Nonempty := by
    rcases initial with h | h
    · obtain ⟨b, hb, hlt, hcard⟩ := four_above h
      exact ⟨b, mem_filter.mpr ⟨mem_union_left _ hb, hlt.le, Or.inl hcard⟩⟩
    · obtain ⟨b, hb, hlt, hcard⟩ := four_above h
      exact ⟨b, mem_filter.mpr ⟨mem_union_right _ hb, hlt.le, Or.inr hcard⟩⟩
  let b := C.max' hC
  have bb := (mem_filter.mp (max'_mem C hC)).2.1
  have bp : 0 < b := zero_lt_one.trans_le bb
  have upS : (S.filter (b < ·)).card ≤ 3 := by
    by_contra! large
    obtain ⟨t, ht, hbt, hcard⟩ := four_above (show 4 ≤ (S.filter (b < ·)).card by omega)
    have tm : t ∈ C := mem_filter.mpr ⟨mem_union_left _ ht, bb.trans hbt.le, Or.inl hcard⟩
    exact hbt.not_ge (le_max' C t tm)
  have upU : (U.filter (b < ·)).card ≤ 3 := by
    by_contra! large
    obtain ⟨t, ht, hbt, hcard⟩ := four_above (show 4 ≤ (U.filter (b < ·)).card by omega)
    have tm : t ∈ C := mem_filter.mpr ⟨mem_union_right _ ht, bb.trans hbt.le, Or.inr hcard⟩
    exact hbt.not_ge (le_max' C t tm)
  have orient (T : Finset ℝ) (Tpos : ∀ x ∈ T, 0 < x) (Tcard : 13 ≤ T.card)
      (upper : 4 ≤ (T.filter (b ≤ ·)).card) (strictUpper : (T.filter (b < ·)).card ≤ 3)
      (opposite : ((T.image Inv.inv).filter (b < ·)).card ≤ 3) :
      b ∈ T ∧ ∃ c ∈ T, ∃ d ∈ T, ∃ e ∈ T,
        1 ≤ b ∧ b < c ∧ c < d ∧ d < e ∧ 6 ≤ (T.filter (fun x => 1 / b ≤ x ∧ x < b)).card := by
    let W := T.filter (b < ·)
    have highSub : T.filter (b ≤ ·) ⊆ insert b W := by
      intro x hx
      obtain ⟨hx, hbx⟩ := mem_filter.mp hx
      rcases hbx.eq_or_lt with h | h
      · exact mem_insert.mpr (Or.inl h.symm)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hx, h⟩))
    have bound : (T.filter (b ≤ ·)).card ≤ W.card + 1 :=
      (card_le_card highSub).trans (card_insert_le b W)
    change W.card ≤ 3 at strictUpper
    have wc : W.card = 3 := by omega
    have bmem : b ∈ T := by
      by_contra nb
      have hi : T.filter (b ≤ ·) ⊆ W := by
        intro x hx
        obtain ⟨hx, hle⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, hle.lt_of_ne (fun he => nb (he ▸ hx))⟩
      have := card_le_card hi
      omega
    let f := W.orderEmbOfFin wc
    have fm (i : Fin 3) : f i ∈ W := orderEmbOfFin_mem W wc i
    have lc := congrArg Finset.card (inv_filter T Tpos bp)
    rw [card_image_of_injective _ inv_injective] at lc
    have cover : T ⊆ (T.filter (b ≤ ·)) ∪ (T.filter (· < 1 / b)) ∪
        (T.filter (fun x => 1 / b ≤ x ∧ x < b)) := by
      intro x hx
      by_cases high : b ≤ x
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, high⟩))
      by_cases low : x < 1 / b
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, low⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, le_of_not_gt low, lt_of_not_ge high⟩)
    have hsize := (card_le_card cover).trans (card_union_le _ _)
    have hu := card_union_le (T.filter (b ≤ ·)) (T.filter (· < 1 / b))
    refine ⟨bmem, f 0, (mem_filter.mp (fm 0)).1, f 1, (mem_filter.mp (fm 1)).1,
       f 2, (mem_filter.mp (fm 2)).1, bb, (mem_filter.mp (fm 0)).2,
       f.strictMono (by decide), f.strictMono (by decide), ?_⟩
    omega
  rcases (mem_filter.mp (max'_mem C hC)).2.2 with high | high
  · exact ⟨S, Or.inl rfl, b, orient S hs hn high upS upU⟩
  · exact ⟨U, Or.inr rfl, b, orient U u_pos (by omega) high upU (u_inv ▸ upS)⟩

theorem thirteen_parameters (S : Finset ℝ) (hs : ∀ x ∈ S, 0 < x) (hn : 13 ≤ S.card) :
    ∃ T : Finset ℝ, (T = S ∨ T = S.image Inv.inv) ∧
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T, ∃ e ∈ T,
        a < b ∧ b < c ∧ c < d ∧ d < e ∧ Function.Injective (tripleValues a b c d e) := by
  classical
  obtain ⟨T, ht, b, hb, c, hc, d, hd, e, he, one, hbc, hcd, hde, hcard⟩ := four_and_six S hs hn
  obtain ⟨a, ha, inj⟩ := exists_distinct_expressions _ b c d e one hbc hcd hde
    (fun _ hx => (mem_filter.mp hx).2) hcard
  exact ⟨T, ht, a, (mem_filter.mp ha).1, b, hb, c, hc, d, hd, e, he,
    (mem_filter.mp ha).2.2, hbc, hcd, hde, inj⟩

end OMA.RectangularHyperbola




namespace OMA.HyperbolaCircle

/-- Equal squared distances of two distinct points of uv = k give a linear identity for the centre. -/
theorem chord_identity {k u v ox oy r : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v)
    (he : (u - ox)^2 + (k / u - oy)^2 = r)
    (hf : (v - ox)^2 + (k / v - oy)^2 = r) :
    2 * u * v * ox - 2 * k * oy = (u + v) * (u * v - k^2 / (u * v)) := by
  have hzero : ((u - ox)^2 + (k / u - oy)^2) - ((v - ox)^2 + (k / v - oy)^2) = 0 := by
    linarith
  have formula :
      ((u - ox)^2 + (k / u - oy)^2) - ((v - ox)^2 + (k / v - oy)^2) =
      (u - v) * ((u + v) * (u * v - k^2 / (u * v)) - (2 * u * v * ox - 2 * k * oy)) /
        (u * v) := by
    field_simp
    ring
  rw [formula, div_eq_zero_iff, mul_eq_zero] at hzero
  rcases hzero with ((h | h) | h)
  · exact False.elim (hne (sub_eq_zero.mp h))
  · exact (sub_eq_zero.mp h).symm
  · exact False.elim (mul_ne_zero hu hv h)

/-- Circumradius formula for three distinct points of the rectangular hyperbola uv = k. -/
theorem radius_formula {k u v w ox oy r : ℝ} (hk : k ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he : (u - ox)^2 + (k / u - oy)^2 = r^2)
    (hf : (v - ox)^2 + (k / v - oy)^2 = r^2)
    (hg : (w - ox)^2 + (k / w - oy)^2 = r^2) :
    4 * r^2 =
      u^2 * v^2 * w^2 / k^2 + u^2 + v^2 + w^2 +
      k^2 / u^2 + k^2 / v^2 + k^2 / w^2 + k^4 / (u^2 * v^2 * w^2) := by
  have ec := chord_identity hu hv huv he hf
  have ed := chord_identity hu hw huw he hg
  let cx := (u + v + w + k^2 / (u * v * w)) / 2
  let cy := (k / u + k / v + k / w + u * v * w / k) / 2
  have ex : (u + v) * (u * v - k^2 / (u * v)) - (u + w) * (u * w - k^2 / (u * w)) =
      2 * u * (v - w) * cx := by
    dsimp only [cx]
    field_simp
    ring
  have ex' : 2 * u * (v - w) * (ox - cx) = 0 := by
    calc
      _ = (2 * u * v * ox - 2 * k * oy) - (2 * u * w * ox - 2 * k * oy) -
        2 * u * (v - w) * cx := by ring
      _ = 0 := by rw [ec, ed, ex, sub_self]
  have hx : ox = cx :=
    sub_eq_zero.mp ((mul_eq_zero.mp ex').resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hu) (sub_ne_zero.mpr hvw)))
  have ecy : 2 * u * v * cx - 2 * k * cy = (u + v) * (u * v - k^2 / (u * v)) := by
    dsimp only [cx, cy]
    field_simp
    ring
  have ey' : (2 * k) * (oy - cy) = 0 := by
    rw [hx] at ec
    calc
      _ = (2 * u * v * cx - 2 * k * cy) - (2 * u * v * cx - 2 * k * oy) := by ring
      _ = 0 := by rw [ec, ecy, sub_self]
  have hy : oy = cy := sub_eq_zero.mp ((mul_eq_zero.mp ey').resolve_left (mul_ne_zero two_ne_zero hk))
  rw [← he, hx, hy]
  dsimp only [cx, cy]
  field_simp
  ring

end OMA.HyperbolaCircle


namespace OMA.RectangularHyperbola
open Finset EuclideanGeometry Erdos827

private def tripleLabels : Fin 10 → Finset (Fin 5) :=
  ![{0,1,2}, {0,1,3}, {0,1,4}, {0,2,3}, {0,2,4}, {0,3,4},
    {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}]

private theorem tripleLabels_surj :
    ∀ s : Finset (Fin 5), s.card = 3 → ∃ i : Fin 10, tripleLabels i = s := by decide

private theorem radiusExpr_inv (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    radiusExpr x⁻¹ y⁻¹ z⁻¹ = radiusExpr x y z := by
  unfold radiusExpr
  field_simp
  ring

/-- The rectangular-hyperbola case is invariant under a translation and an orthogonal
    coordinate change. Coordinates are taken in any frame preserving squared distance. -/
theorem exists_rainbow_in_frame (Z : Finset ℝ²) (u v : ℝ² → ℝ) (K : ℝ) (hK : 0 < K)
    (metric : ∀ p q : ℝ², dist p q ^ 2 = (u p - u q)^2 + (v p - v q)^2)
    (curve : ∀ p ∈ Z, u p * v p = K)
    (no_opposite : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → u p ≠ -u q ∨ v p ≠ -v q)
    (size : 13 ≤ Z.card) :
    ∃ Y ⊆ Z, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  classical
  have nz (p : ℝ²) (hp : p ∈ Z) : u p ≠ 0 := by
    intro ez
    have he := curve p hp
    rw [ez, zero_mul] at he
    exact hK.ne' he.symm
  have graph (p : ℝ²) (hp : p ∈ Z) : v p = K / u p := by
    apply (eq_div_iff (nz p hp)).mpr
    exact (mul_comm _ _).trans (curve p hp)
  let s (p : ℝ²) := u p ^ 2 / K
  have sp (p : ℝ²) (hp : p ∈ Z) : 0 < s p := by
    exact div_pos (sq_pos_of_ne_zero (nz p hp)) hK
  have sinj : Set.InjOn s Z := by
    intro p hp q hq eq
    have heq : u p ^ 2 = u q ^ 2 := (div_left_inj' hK.ne').mp eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · have hv : v p = v q := by rw [graph p hp, graph q hq, h]
      have hd : dist p q = 0 := by nlinarith [metric p q]
      exact dist_eq_zero.mp hd
    · by_contra nepq
      have hv : v p = -v q := by rw [graph p hp, graph q hq, h, div_neg]
      exact (no_opposite p hp q hq nepq).elim (fun hne => hne h) (fun hne => hne hv)
  let S := Z.image s
  have sc : S.card = Z.card := card_image_of_injOn sinj
  have poss (t : ℝ) (ht : t ∈ S) : 0 < t := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    exact sp p hp
  obtain ⟨T, ht, a, ha, b, hb, c, hc, d, hd, e, he, hab, hbc, hcd, hde, hval⟩ :=
    thirteen_parameters S poss (sc.symm ▸ size)
  obtain ⟨g, hg, hsymm⟩ : ∃ g : ℝ² → ℝ, Z.image g = T ∧
      ∀ p ∈ Z, ∀ q ∈ Z, ∀ t ∈ Z,
        radiusExpr (g p) (g q) (g t) = radiusExpr (s p) (s q) (s t) := by
    rcases ht with eq | eq
    · exact ⟨s, eq.symm, fun _ _ _ _ _ _ => rfl⟩
    · refine ⟨fun p => (s p)⁻¹, ?_, ?_⟩
      · rw [eq]
        change Z.image (Inv.inv ∘ s) = (Z.image s).image Inv.inv
        rw [image_image]
      · intro p hp q hq t htz
        exact radiusExpr_inv _ _ _ (sp p hp).ne' (sp q hq).ne' (sp t htz).ne'
  have pre (x : ℝ) (hx : x ∈ T) : ∃ p ∈ Z, g p = x := mem_image.mp (hg.symm ▸ hx)
  obtain ⟨p₀, hm₀, hp₀⟩ := pre a ha
  obtain ⟨p₁, hm₁, hp₁⟩ := pre b hb
  obtain ⟨p₂, hm₂, hp₂⟩ := pre c hc
  obtain ⟨p₃, hm₃, hp₃⟩ := pre d hd
  obtain ⟨p₄, hm₄, hp₄⟩ := pre e he
  let P : Fin 5 → ℝ² := ![p₀,p₁,p₂,p₃,p₄]
  let val : Fin 5 → ℝ := ![a,b,c,d,e]
  have gP (i : Fin 5) : g (P i) = val i := by
    fin_cases i
    exacts [hp₀, hp₁, hp₂, hp₃, hp₄]
  have pZ (i : Fin 5) : P i ∈ Z := by
    fin_cases i
    exacts [hm₀, hm₁, hm₂, hm₃, hm₄]
  have vinj : Function.Injective val := by
    have hv : StrictMono val := Fin.strictMono_iff_lt_succ.mpr (by
      intro i
      fin_cases i
      exacts [hab, hbc, hcd, hde])
    exact hv.injective
  have pinj : Function.Injective P := fun i j h =>
    vinj ((gP i).symm.trans ((congrArg g h).trans (gP j)))
  let Y := univ.image P
  have yZ : Y ⊆ Z := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact pZ i
  have yc : Y.card = 5 := by rw [card_image_of_injective _ pinj, card_univ]; rfl
  refine ⟨Y, yZ, yc, ?_⟩
  have enumerate (E : Finset ℝ²) (es : E ⊆ Y) (ec : E.card = 3) :
      ∃ i : Fin 10, (tripleLabels i).image P = E := by
    let J := univ.filter (fun i => P i ∈ E)
    have Je : J.image P = E := by
      ext p
      constructor
      · intro hp
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp hi).2
      · intro hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp (es hp)
        exact mem_image_of_mem P (mem_filter.mpr ⟨mem_univ _, hp⟩)
    have jc : J.card = 3 := by
      rw [← card_image_of_injective J pinj, Je, ec]
    obtain ⟨i, hi⟩ := tripleLabels_surj J jc
    exact ⟨i, hi ▸ Je⟩
  have formula (p q t : ℝ²) (ph : p ∈ Z) (qh : q ∈ Z) (th : t ∈ Z)
      (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) (r : ℝ)
      (on : OnCircleOfRadius {p,q,t} r) :
      4 * r^2 = K * radiusExpr (g p) (g q) (g t) := by
    obtain ⟨o, on⟩ := on
    have sqeq (w : ℝ²) (wh : w ∈ Z) (hr : dist w o = r) :
        (u w - u o)^2 + (K / u w - v o)^2 = r^2 := by
      rw [← graph w wh, ← metric, hr]
    have une {x y : ℝ²} (hx : x ∈ Z) (hy : y ∈ Z) (ne : x ≠ y) : u x ≠ u y := by
      intro eq
      have heq : v x = v y := by rw [graph x hx, graph y hy, eq]
      have hz : dist x y = 0 := by nlinarith [metric x y]
      exact ne (dist_eq_zero.mp hz)
    rw [hsymm p ph q qh t th]
    have f := OMA.HyperbolaCircle.radius_formula hK.ne' (nz p ph) (nz q qh) (nz t th)
      (une ph qh hpq) (une ph th hpt) (une qh th hqt)
      (sqeq p ph (on p (by simp))) (sqeq q qh (on q (by simp))) (sqeq t th (on t (by simp)))
    rw [f]
    dsimp only [s, radiusExpr]
    have up := nz p ph
    have uq := nz q qh
    have ut := nz t th
    field_simp
  have forLabel (i : Fin 10) (r : ℝ) (hr : OnCircleOfRadius ((tripleLabels i).image P) r) :
      4 * r^2 = K * tripleValues a b c d e i := by
    have ne (i j : Fin 5) (h : i ≠ j) : P i ≠ P j := fun h' => h (pinj h')
    have convertFormula (i j l : Fin 5) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
        (h : OnCircleOfRadius (({i,j,l} : Finset (Fin 5)).image P) r) :
        4 * r^2 = K * radiusExpr (val i) (val j) (val l) := by
      simp only [image_insert, image_singleton] at h
      rw [← gP i, ← gP j, ← gP l]
      exact formula (P i) (P j) (P l) (pZ i) (pZ j) (pZ l) (ne i j hij) (ne i l hil) (ne j l hjl) r h
    fin_cases i
    exacts [convertFormula 0 1 2 (by decide) (by decide) (by decide) hr,
      convertFormula 0 1 3 (by decide) (by decide) (by decide) hr,
      convertFormula 0 1 4 (by decide) (by decide) (by decide) hr,
      convertFormula 0 2 3 (by decide) (by decide) (by decide) hr,
      convertFormula 0 2 4 (by decide) (by decide) (by decide) hr,
      convertFormula 0 3 4 (by decide) (by decide) (by decide) hr,
      convertFormula 1 2 3 (by decide) (by decide) (by decide) hr,
      convertFormula 1 2 4 (by decide) (by decide) (by decide) hr,
      convertFormula 1 3 4 (by decide) (by decide) (by decide) hr,
      convertFormula 2 3 4 (by decide) (by decide) (by decide) hr]
  intro A aY B bY a3 b3 neq r ra rb
  obtain ⟨i, hi⟩ := enumerate A aY a3
  obtain ⟨j, hj⟩ := enumerate B bY b3
  have e1 := forLabel i r (hi.symm ▸ ra)
  have e2 := forLabel j r (hj.symm ▸ rb)
  have hEq := hval (mul_left_cancel₀ hK.ne' (e1.symm.trans e2))
  exact neq (hi.symm.trans (hEq ▸ hj))

end OMA.RectangularHyperbola


namespace OMA.RectangularHyperbola
open Finset EuclideanGeometry Erdos827

private theorem orthogonal_factors (A B : ℝ) (hn : A ≠ 0 ∨ B ≠ 0) :
    ∃ r c s : ℝ, r ≠ 0 ∧ c^2 + s^2 = 1 ∧ (2*r*c)*s = A ∧ r*(c^2 - s^2) = B := by
  by_cases ha : A = 0
  · exact ⟨B, 1, 0, hn.resolve_left (not_not.mpr ha), by simp, by simp [ha], by simp⟩
  · let r := Real.sqrt (A^2 + B^2)
    have hrp : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r^2 = A^2 + B^2 := Real.sq_sqrt (by positivity)
    have hb : -r < B := by
      by_contra! h
      nlinarith [sq_pos_of_ne_zero ha, mul_nonneg (show 0 ≤ -B from by linarith)
        (show 0 ≤ r + -B from by linarith), sq_nonneg (r + B)]
    let c := Real.sqrt ((r+B)/(2*r))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))
    have hc2 : c^2 = (r+B)/(2*r) := Real.sq_sqrt (div_pos (by linarith) (by positivity)).le
    let s := A/(2*r*c)
    have hmul : (2*r*c)*s = A := by dsimp only [s]; field_simp
    have hcMul : (2*r)*c^2 = r+B := by
      rw [hc2]
      field_simp
    have hsMul : (2*r)*s^2 = r-B := by
      have hcalc : ((2*r)*c^2) * ((2*r)*s^2) = A^2 := by
        rw [← hmul]
        ring
      rw [hcMul] at hcalc
      have hcalc' : (r+B) * (r-B) = A^2 := by nlinarith
      exact mul_left_cancel₀ (show r+B ≠ 0 by linarith) (hcalc.trans hcalc'.symm)
    refine ⟨r,c,s,hrp.ne',?_,hmul,?_⟩
    · apply mul_left_cancel₀ (show 2*r ≠ 0 by positivity)
      rw [mul_add, hcMul, hsMul]
      ring
    · have hlin : 2 * (r*(c^2 - s^2)) = 2*B := by
        calc
          _ = (2*r)*c^2 - (2*r)*s^2 := by ring
          _ = _ := by rw [hcMul, hsMul]; ring
      linarith

private theorem line_card (X Z : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²)) (sub : Z ⊆ X)
    (col : Collinear ℝ (Z : Set ℝ²)) : Z.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨T, ts, tc⟩ := exists_subset_card_eq (show 3 ≤ Z.card by omega)
  obtain ⟨p,q,t,pq,pt,qt,rfl⟩ := card_eq_three.mp tc
  have hp : p ∈ X := sub (ts (by simp))
  have hq : q ∈ X := sub (ts (by simp))
  have ht : t ∈ X := sub (ts (by simp))
  have sub' : ({p,q,t} : Set ℝ²) ⊆ (Z : Set ℝ²) := by
    simpa only [coe_insert, coe_singleton] using
      (show (↑({p,q,t} : Finset ℝ²) : Set ℝ²) ⊆ ↑Z from ts)
  exact gp.1 hp hq ht pq qt pt (col.subset sub')

/-- A rectangular conic with thirteen points and no antipodal pair has five points with
    pairwise distinct circumradii. The pair of perpendicular lines cannot contain thirteen
    points in general position. -/
theorem thirteen_conic_points (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (A B D E F : ℝ) (hn : A ≠ 0 ∨ B ≠ 0)
    (Z : Finset ℝ²) (zs : Z ⊆ X) (zc : 13 ≤ Z.card)
    (curve : ∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0)
    (opp : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨r,c,s,hr,unit,hA,hB⟩ := orthogonal_factors A B hn
  let Δ := A^2 + B^2
  have delta : 0 < Δ := by
    dsimp [Δ]
    rcases hn with hn | hn <;> positivity
  let x := -(A*D+B*E)/(2*Δ)
  let y := (A*E-B*D)/(2*Δ)
  have xlin : 2*(A*x+B*y) = -D := by
    dsimp [x, y, Δ] at *
    field_simp
    ring
  have ylin : 2*(B*x-A*y) = -E := by
    dsimp [x, y, Δ] at *
    field_simp
    ring
  let u (p : ℝ²) := c*(p 0-x)-s*(p 1-y)
  let v (p : ℝ²) := s*(p 0-x)+c*(p 1-y)
  let Q (m n : ℝ) := A*(m^2-n^2)+2*B*(m*n)
  let K := (Q x y - F)/(2*r)
  have metric (p q : ℝ²) :
      dist p q ^ 2 = (u p-u q)^2+(v p-v q)^2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    dsimp [u,v]
    linear_combination -((p 0-q 0)^2+(p 1-q 1)^2)*unit
  have hcurve (p : ℝ²) (hp : p ∈ Z) : u p*v p = K := by
    have e : (2*r)*(u p*v p) = Q (p 0-x) (p 1-y) := by
      dsimp [u,v,Q]
      linear_combination ((p 0-x)^2-(p 1-y)^2)*hA +
        (2*(p 0-x)*(p 1-y))*hB
    have shift : Q (p 0-x) (p 1-y) = Q (p 0) (p 1) + D*p 0 + E*p 1 + Q x y := by
      dsimp [Q]
      linear_combination -(p 0)*xlin - (p 1)*ylin
    apply (eq_div_iff (mul_ne_zero two_ne_zero hr)).mpr
    rw [mul_comm, e, shift]
    dsimp [Q]
    linarith [curve p hp]
  have recX (p : ℝ²) : p 0-x = c*u p+s*v p := by
    dsimp [u,v]
    linear_combination -(p 0-x)*unit
  have recY (p : ℝ²) : p 1-y = -s*u p+c*v p := by
    dsimp [u,v]
    linear_combination -(p 1-y)*unit
  have opp' (p : ℝ²) (pZ : p ∈ Z) (q : ℝ²) (qZ : q ∈ Z) (ne : p ≠ q) :
      u p ≠ -u q ∨ v p ≠ -v q := by
    by_contra! hs
    have xeq : p 0+q 0 = 2*x := by
      have fx := recX p
      rw [hs.1, hs.2] at fx
      linarith [recX q]
    have yeq : p 1+q 1 = 2*y := by
      linarith [recY p, recY q, congrArg (fun z => (-s)*z) hs.1, congrArg (fun z => c*z) hs.2]
    rcases opp p pZ q qZ ne with hz | hz
    · apply hz
      rw [xeq]
      dsimp only [x,Δ]
      field_simp [show A^2+B^2 ≠ 0 from delta.ne']
      ring
    · apply hz
      rw [yeq]
      dsimp only [y,Δ]
      field_simp [show A^2+B^2 ≠ 0 from delta.ne']
      ring
  have kn : K ≠ 0 := by
    intro k0
    let U := Z.filter (fun p => u p = 0)
    let V := Z.filter (fun p => v p = 0)
    let center : ℝ² := WithLp.toLp 2 ![x,y]
    have cu : Collinear ℝ (U : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨center, WithLp.toLp 2 ![s,c], ?_⟩
      intro p hp
      have e := (mem_filter.mp (show p ∈ U from hp)).2
      refine ⟨v p, ?_⟩
      ext i
      fin_cases i
      · change p 0 = v p*s+x
        have h := recX p
        rw [e, mul_zero, zero_add] at h
        linarith
      · change p 1 = v p*c+y
        have h := recY p
        rw [e, mul_zero, zero_add] at h
        linarith
    have cv : Collinear ℝ (V : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨center, WithLp.toLp 2 ![c,-s], ?_⟩
      intro p hp
      have e := (mem_filter.mp (show p ∈ V from hp)).2
      refine ⟨u p, ?_⟩
      ext i
      fin_cases i
      · change p 0 = u p*c+x
        have h := recX p
        rw [e, mul_zero, add_zero] at h
        linarith
      · change p 1 = u p*(-s)+y
        have h := recY p
        rw [e, mul_zero, add_zero] at h
        linarith
    have mix : Z ⊆ U ∪ V := by
      intro p hp
      rcases mul_eq_zero.mp ((hcurve p hp).trans k0) with e | e
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,e⟩)
    have hu := line_card X U gp ((filter_subset _ _).trans zs) cu
    have hv := line_card X V gp ((filter_subset _ _).trans zs) cv
    have hsum := (card_le_card mix).trans (card_union_le U V)
    omega
  rcases lt_or_gt_of_ne kn with kl | kp
  · have mv (p q : ℝ²) :
        dist p q ^ 2 = (u p-u q)^2+((-v p)-(-v q))^2 := by rw [metric]; ring
    have cc (p : ℝ²) (hp : p ∈ Z) : u p*(-v p) = -K := by rw [mul_neg, hcurve p hp]
    have oo (p : ℝ²) (hp : p ∈ Z) (q : ℝ²) (hq : q ∈ Z) (ne : p ≠ q) :
        u p ≠ -u q ∨ -v p ≠ -(-v q) := by
      exact (opp' p hp q hq ne).imp id (fun nv eq => nv (by linarith))
    obtain ⟨Y, ys, yc, rY⟩ := exists_rainbow_in_frame Z u (fun p => -v p) (-K) (by linarith) mv cc oo zc
    exact ⟨Y, ys.trans zs, yc, rY⟩
  · obtain ⟨Y, ys, yc, rY⟩ := exists_rainbow_in_frame Z u v K kp metric hcurve opp' zc
    exact ⟨Y, ys.trans zs, yc, rY⟩

end OMA.RectangularHyperbola

