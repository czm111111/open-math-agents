import OMAStatements.S_mo_234844

open Filter MeasureTheory Set OMA.S_mo_234844
open scoped Topology

private theorem local_energy_eq {n : ℕ}
    (L : Space n → ℝ → (Space n →L[ℝ] ℝ) → ℝ)
    {D U : Set (Space n)} {u v : Space n → ℝ}
    (hD : MeasurableSet D) (hU : IsOpen U) (hDU : D ⊆ U) (huv : EqOn u v U) :
    energy L D u = energy L D v := by
  apply setIntegral_congr_fun hD
  intro x hx
  have hnear : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hU.mem_nhds (hDU hx)) huv
  change L x (u x) (fderiv ℝ u x) = L x (v x) (fderiv ℝ v x)
  rw [huv (hDU hx), hnear.fderiv_eq (𝕜 := ℝ)]

theorem OMA.solution : type_of% @OMA.S_mo_234844.main := by
  classical
  intro n L D₁ D₂ U V B g hD₁ hD₂ hDisjoint hU hV hCover hDU hDV A J₁ J₂ J S W hA hIntegrable hBelow
  have split_energy (u) (hu : u ∈ A) : J u = J₁ u + J₂ u := by
    exact setIntegral_union hDisjoint hD₂
      ((hIntegrable u hu).mono_set subset_union_left)
      ((hIntegrable u hu).mono_set subset_union_right)
  have glued_energy (u) (hu : u ∈ A) (v) (hv : v ∈ S u) :
      J₁ u + J₂ v ∈ J '' A := by
    let w := U.piecewise u v
    have onU : EqOn w u U := fun x hx => by simp [w, hx]
    have onV : EqOn w v V := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact (onU hxU).trans (hv.2 ⟨hxU, hx⟩).symm
      · simp [w, hxU]
    have hw : w ∈ A := by
      refine ⟨contDiff_iff_contDiffAt.2 ?_, ?_⟩
      · intro x
        have hx : x ∈ U ∪ V := by rw [hCover]; exact mem_univ x
        rcases hx with hx | hx
        · exact hu.1.contDiffAt.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) onU)
        · exact hv.1.1.contDiffAt.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hV.mem_nhds hx) onV)
      · intro x hx
        by_cases hxU : x ∈ U
        · exact (onU hxU).trans (hu.2 hx)
        · simpa [w, hxU] using hv.1.2 hx
    refine ⟨w, hw, ?_⟩
    change J w = energy L D₁ u + energy L D₂ v
    calc
      J w = energy L D₁ w + energy L D₂ w := split_energy w hw
      _ = _ := by rw [local_energy_eq L hD₁ hU hDU onU, local_energy_eq L hD₂ hV hDV onV]
  have self_state (u) (hu : u ∈ A) : u ∈ S u := ⟨hu, fun _ _ => rfl⟩
  have state_nonempty (u) (hu : u ∈ A) : (J₂ '' S u).Nonempty :=
    ⟨J₂ u, ⟨u, self_state u hu, rfl⟩⟩
  have state_below (u) (hu : u ∈ A) : BddBelow (J₂ '' S u) := by
    obtain ⟨lower, hlower⟩ := hBelow
    refine ⟨lower - J₁ u, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hbound := hlower (glued_energy u hu v hv)
    linarith
  have lower_value (u) (hu : u ∈ A) : sInf (J '' A) ≤ J₁ u + W u := by
    have hlower : sInf (J '' A) - J₁ u ≤ W u := by
      apply le_csInf (state_nonempty u hu)
      rintro _ ⟨v, hv, rfl⟩
      have hbound := csInf_le hBelow (glued_energy u hu v hv)
      linarith
    linarith
  let T := (fun u => J₁ u + W u) '' A
  have hTBelow : BddBelow T := by
    refine ⟨sInf (J '' A), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact lower_value u hu
  constructor
  · change sInf (J '' A) = sInf T
    apply le_antisymm
    · apply le_csInf (hA.image _)
      rintro _ ⟨u, hu, rfl⟩
      exact lower_value u hu
    · apply le_csInf (hA.image J)
      rintro _ ⟨u, hu, rfl⟩
      have hW : W u ≤ J₂ u := csInf_le (state_below u hu) ⟨u, self_state u hu, rfl⟩
      calc
        sInf T ≤ J₁ u + W u := csInf_le hTBelow ⟨u, hu, rfl⟩
        _ ≤ J₁ u + J₂ u := by linarith
        _ = J u := (split_energy u hu).symm
  · intro u hu hmin
    apply le_antisymm
    · apply le_csInf (state_nonempty u hu)
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, heq⟩ := glued_energy u hu v hv
      have hcompare := hmin w hw
      rw [heq, split_energy u hu] at hcompare
      linarith
    · exact csInf_le (state_below u hu) ⟨u, self_state u hu, rfl⟩
