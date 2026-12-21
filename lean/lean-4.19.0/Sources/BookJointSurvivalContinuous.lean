module

public import BookJointSurvivalFirstRead
public import PriorityClockLaw
@[expose] public section

/-!
# Exact atomless first-read comparison

A measurable adaptive coordinate permutation with a genuine inverse
preserves the product law. The completed off-core program must supply
measurability of its encoder and of whatever event is being integrated.
No absolute error from discretizing the clocks is used.
-/

namespace JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set JSP960.BookSingleSurvival
open scoped ENNReal

theorem measurePreserving_piecewise {X J : Type*} [MeasurableSpace X] [Fintype J]
    (ν : Measure X) (F : X ≃ X)
    (pieces : J → Set X) (tr : J → MeasurableEquiv X X)
    (hMeas : ∀ j, MeasurableSet (pieces j))
    (hCover : ∀ x, ∃ j, x ∈ pieces j)
    (hDisj : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (hTr : ∀ j, MeasurePreserving (tr j) ν ν)
    (hF : ∀ j, ∀ x ∈ pieces j, F x = tr j x) :
    MeasurePreserving F ν ν := by
  classical
  have hpre (s : Set X) : F ⁻¹' s = ⋃ j, pieces j ∩ tr j ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff]
    refine ⟨fun hx => ?_,?_⟩
    · obtain ⟨j,hj⟩ := hCover x
      exact ⟨j,hj,hF j x hj ▸ hx⟩
    · rintro ⟨j,hj,hs⟩
      exact (hF j x hj).symm ▸ hs
  have Fm : Measurable F := by
    intro s hs
    rw [hpre]
    exact MeasurableSet.iUnion fun j => (hMeas j).inter (hs.preimage (tr j).measurable)
  refine ⟨Fm,?_⟩
  ext s hs
  rw [Measure.map_apply Fm hs,hpre]
  let P : J → Set X := fun j => (tr j).symm ⁻¹' pieces j
  have hPm (j : J) : MeasurableSet (P j) := (hMeas j).preimage (tr j).symm.measurable
  have hPDis : Pairwise (fun i j => Disjoint (P i ∩ s) (P j ∩ s)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    have hi : ((tr i).symm y) ∈ pieces i := hyi.1
    have hj : ((tr j).symm y) ∈ pieces j := hyj.1
    have hfi : F ((tr i).symm y) = y := by rw [hF i _ hi,(tr i).apply_symm_apply]
    have hfj : F ((tr j).symm y) = y := by rw [hF j _ hj,(tr j).apply_symm_apply]
    have hEq := F.injective (hfi.trans hfj.symm)
    exact Set.disjoint_left.mp (hDisj hij) hi (hEq.symm ▸ hj)
  have hPCover : (⋃ j, P j ∩ s) = s := by
    ext y
    simp only [Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · rintro ⟨j,_,h⟩
      exact h
    · intro hy
      obtain ⟨j,hj⟩ := hCover (F.symm y)
      have hEq : (tr j).symm y = F.symm y := by
        apply (tr j).injective
        rw [(tr j).apply_symm_apply,← hF j _ hj,F.apply_symm_apply]
      exact ⟨j,by simpa only [P,Set.mem_preimage,hEq] using hj,hy⟩
  have hA (j : J) : pieces j ∩ tr j ⁻¹' s = tr j ⁻¹' (P j ∩ s) := by
    ext x
    simp [P]
  have hQDis : Pairwise (fun i j =>
      Disjoint (pieces i ∩ tr i ⁻¹' s) (pieces j ∩ tr j ⁻¹' s)) := by
    intro i j hij
    exact (hDisj hij).mono Set.inter_subset_left Set.inter_subset_left
  calc
    _ = ∑' j, ν (pieces j ∩ tr j ⁻¹' s) :=
      measure_iUnion hQDis (fun j => (hMeas j).inter (hs.preimage (tr j).measurable))
    _ = ∑' j, ν (P j ∩ s) := by
      apply tsum_congr
      intro j
      rw [hA j]
      exact (hTr j).measure_preimage ((hPm j).inter hs).nullMeasurableSet
    _ = ν (⋃ j, P j ∩ s) := (measure_iUnion hPDis (fun j => (hPm j).inter hs)).symm
    _ = ν s := by rw [hPCover]

universe u v w z

variable {O : Type u} {K : Type v} {V : Type w} {A : Type z}
variable [DecidableEq O] [DecidableEq K]

theorem encode_is_coordinate_permutation (kind : O → K) (P : Program O V A)
    (s : Seen O K) (x : Tape O K V) :
    ∃ σ : Equiv.Perm (O ⊕ K), encode kind P s x = x ∘ σ := by
  induction P generalizing s x with
  | stop a => exact ⟨Equiv.refl _,rfl⟩
  | ask o cont ih =>
    cases hCur : s (kind o) with
    | none =>
      let sw := Equiv.swap (Sum.inl o) (Sum.inr (kind o))
      obtain ⟨σ,hσ⟩ := ih (x (.inl o)) (remember s (kind o) o) (exchange o (kind o) x)
      refine ⟨σ.trans sw,?_⟩
      simpa only [encode,hCur,exchange,Function.comp_def,Equiv.trans_apply,sw] using hσ
    | some p =>
      by_cases h : p = o
      · simpa only [encode,hCur,h,ite_true] using ih (x (.inr (kind o))) s x
      · exact ⟨Equiv.refl _,by simp [encode,hCur,h]⟩

variable [Fintype O] [Fintype K]
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- A measurable bijection, each of whose moves permutes the clock
coordinates, preserves the exact clock measure. -/
theorem coordinate_equiv_preserves {I : Type*} [Fintype I] (F : (I → ℝ) ≃ (I → ℝ))
    (hMeas : Measurable F)
    (hPerm : ∀ x, ∃ σ : Equiv.Perm I, F x = x ∘ σ) :
    MeasurePreserving F (PriorityClockLaw.clockMeasure μ)
      (PriorityClockLaw.clockMeasure μ) := by
  classical
  let J := Equiv.Perm I
  let e := Fintype.equivFin J
  let tr : J → MeasurableEquiv (I → ℝ) (I → ℝ) :=
    fun σ => MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) σ
  let agree : J → Set (I → ℝ) := fun σ =>
    {x | F x = tr σ x}
  have hA (σ : J) : MeasurableSet (agree σ) :=
    measurableSet_eq_fun hMeas (tr σ).measurable
  have hEx (x : I → ℝ) : ∃ σ, x ∈ agree σ := by
    obtain ⟨σ,hσ⟩ := hPerm x
    refine ⟨σ.symm,?_⟩
    change F x = _
    rw [hσ]
    funext j
    simp [tr,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  let pieces : J → Set (I → ℝ) := fun σ =>
    agree σ ∩ ⋂ ρ : J, ⋂ _ : e ρ < e σ, (agree ρ)ᶜ
  apply measurePreserving_piecewise (PriorityClockLaw.clockMeasure μ) F pieces tr
  · intro σ
    exact (hA σ).inter (MeasurableSet.iInter fun ρ =>
      MeasurableSet.iInter fun _ => (hA ρ).compl)
  · intro x
    let S : Finset (Fin (Fintype.card J)) := Finset.univ.filter fun j => x ∈ agree (e.symm j)
    have hS : S.Nonempty := by
      obtain ⟨σ,hx⟩ := hEx x
      exact ⟨e σ,by simpa [S] using hx⟩
    let σ := e.symm (S.min' hS)
    have hMin : S.min' hS ∈ S := Finset.min'_mem S hS
    have hAgree : x ∈ agree σ := (Finset.mem_filter.mp hMin).2
    refine ⟨σ,hAgree,?_⟩
    simp only [Set.mem_iInter,Set.mem_compl_iff]
    intro ρ hlt hx
    have hρ : e ρ ∈ S := by simpa [S] using hx
    have hl := Finset.min'_le S (e ρ) hρ
    exact (not_lt_of_ge hl) (by simpa only [σ, Equiv.apply_symm_apply] using hlt)
  · intro σ ρ hne
    apply Set.disjoint_left.mpr
    intro x hσ hρ
    rcases lt_or_gt_of_ne (fun h => hne (e.injective h)) with h | h
    · exact (by simpa only [pieces,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff] using hρ.2 :
        ∀ i : J, e i < e ρ → x ∉ agree i) σ h hσ.1
    · exact (by simpa only [pieces,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff] using hσ.2 :
        ∀ i : J, e i < e σ → x ∉ agree i) ρ h hρ.1
  · intro σ
    exact PriorityClockLaw.exchangeable μ σ
  · intro σ x hx
    exact hx.1


/-- The pointwise encoder preserves the product law when it is measurable. -/
theorem encode_preserves_continuous_clock_law (kind : O → K) (P : Program O ℝ A)
    (s : Seen O K) (hMeas : Measurable (encode kind P s)) :
    MeasurePreserving (encode kind P s) (PriorityClockLaw.clockMeasure μ)
      (PriorityClockLaw.clockMeasure μ) :=
  coordinate_equiv_preserves μ (tapeEquiv kind P s) hMeas
    (encode_is_coordinate_permutation kind P s)

/-- Upper comparison for the actual atomless future tape. Neither the
conforming event nor the pinned values are substituted for a product
conditional distribution of the genuine transcript. -/
theorem continuous_shared_on_noConflict_le_private (kind : O → K) (P : Program O ℝ A)
    (hMeas : Measurable (encode kind P (fun _ => none))) (good : List O × A → Prop)
    (hEvent : MeasurableSet {x : Tape O K ℝ |
      good (P.run (fun o => x (.inr (kind o)))) ∧
        NoConflict kind (P.run (fun o => x (.inr (kind o)))).1}) :
    PriorityClockLaw.clockMeasure μ {x : Tape O K ℝ |
      good (P.run (fun o => x (.inr (kind o)))) ∧
        NoConflict kind (P.run (fun o => x (.inr (kind o)))).1}
    ≤ PriorityClockLaw.clockMeasure μ {x : Tape O K ℝ |
      good (P.run (fun o => x (.inl o)))} := by
  have hPres := encode_preserves_continuous_clock_law μ kind P (fun _ => none) hMeas
  rw [← hPres.measure_preimage hEvent.nullMeasurableSet]
  apply measure_mono
  intro x hx
  have hEq := decode_run_eq_of_noConflict kind P (encode kind P (fun _ => none) x) hx.2
  rw [decode_encode] at hEq
  change good (P.run (fun o => x (.inl o)))
  rw [hEq]
  exact hx.1

/-- Independent whole private blocks can consist of distinct finite sets
of resource clocks; grouping them does not change the joint product law. -/
theorem block_probability_product {J : Type*} (C : J → Type*) [Fintype J]
    [∀ j, Fintype (C j)]
    (events : (j : J) → Set (C j → ℝ)) (hE : ∀ j, MeasurableSet (events j)) :
    PriorityClockLaw.clockMeasure μ {x : (Σ j, C j) → ℝ |
      ∀ j, (fun c => x ⟨j,c⟩) ∈ events j} =
      ∏ j, PriorityClockLaw.clockMeasure μ (events j) := by
  classical
  let ν : (j : J) → Measure (C j → ℝ) := fun _ => PriorityClockLaw.clockMeasure μ
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
    change IsProbabilityMeasure (PriorityClockLaw.clockMeasure μ (I := C j))
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  let : ∀ j, SigmaFinite (ν j) := fun _ => inferInstance
  let U : ((j : J) → C j → ℝ) → ((Σ j, C j) → ℝ) := Sigma.uncurry
  have hU : Measurable U := Measurable.of_eval (fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  have hEq : Measure.map U (Measure.pi ν) =
      PriorityClockLaw.clockMeasure μ (I := Σ j, C j) := by
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply hU (MeasurableSet.univ_pi hs)]
    have hPre : U ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun j => Set.univ.pi (fun c => s ⟨j,c⟩)) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_univ_pi,U,Sigma.forall]
      rfl
    rw [hPre,Measure.pi_pi,Fintype.prod_sigma]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact Measure.pi_pi (fun _ : C j => μ) _
  rw [← hEq, Measure.map_apply hU]
  · have hPre : U ⁻¹' {x : (Σ j, C j) → ℝ | ∀ j, (fun c => x ⟨j,c⟩) ∈ events j} =
        Set.univ.pi events := by
      ext x
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_univ_pi]
      rfl
    rw [hPre,Measure.pi_pi]
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => (hE j).preimage
      (Measurable.of_eval
        (fun c => measurable_pi_apply (⟨j,c⟩ : Σ j, C j)))


end JSP960.BookJointSurvival.FirstRead

