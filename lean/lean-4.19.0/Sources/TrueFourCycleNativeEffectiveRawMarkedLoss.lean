module

public import TrueFourCycleNativeEffectiveRawReachableMarks
@[expose] public section

/-! Integrate the complement of the common raw guard, keeping the
finite reachable-pivot factor. Null ties and out-of-window values
give no mass; we do not multiply by the ambient tape cardinality. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}
local instance (ban : Finset Offer) : DecidableEq (RealRoutedEffectiveAddress Root g os ban B) := Classical.decEq _
local instance (ban : Finset Offer) : DecidableEq (EffectiveScopedBase g os B ban) := Classical.decEq _

set_option maxHeartbeats 4200000 in
theorem actual_effective_brace_common_raw_guard_loss [Fintype Root]
    (ban : Finset Offer) (num : EffectiveScopedBase g os B ban≃Fin d) (q row : ℕ)
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (hV : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hW : ∀ e,((physicalCatalog g os.toFinset hw).offers e).card≤row)
    (hX : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hV).offers e).card≤row)
    (a b c : Call Root g os B) (hA : supportedFocus a) (hB : supportedFocus b)
    (t₀ t₁ t₂ : ℝ) :
    let clean := actualEffectiveInitialGuard ban q a b t₀ t₁
    let μ : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let f (i : Fin d) := fun x=>activePassiveBrace i (routedBraceScore ban num q a t₀)
      (routedBraceScore ban num q b t₁) (routedBraceScore ban num q c t₂) (ordinalMasterTape num x)
    (∑ i,|(∫ x,f i x ∂μ)-(∫ x,clean.indicator (f i) x ∂μ)|) ≤
      (3*(row:ℝ)+1)^q*(2*(6*(row:ℝ))^q/(q.factorial:ℝ)) := by
  classical
  intro clean μ f
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let K := possibleBranchKeys cat next key q (.inl a)
  let I := K.map num.toEmbedding
  let r (i : Fin 2) : RealRoutedEffectiveCall Root g os ban B := if i.val=0 then .inl a else .inl b
  let t (i : Fin 2) := if i.val=0 then t₀ else t₁
  let bad : Set (ScopeKeys g os B ban Bool→ℝ) :=
    {x | ∃ i : Fin 2,∃ sx : EffectiveScopedBase g os B ban→Bool,
      RawReach (fun z=>x (key z,sx (key z))) cat next q (r i) (t i)}
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  have hRoots (i : Fin 2) : routedSupportedCall ban (r i) := by
    unfold r
    split
    · exact hA
    · exact hB
  have hBad : μ bad≤((2*(6*row)^q:ℕ):ℝ≥0∞)*(q.factorial:ℝ≥0∞)⁻¹ :=
    actual_routed_effective_common_raw_cutoff ban row hw hV hW hX r hRoots t q
  have hMass : (μ bad).toReal≤2*(6*(row:ℝ))^q/(q.factorial:ℝ) := by
    have hFin : ((2*(6*row)^q:ℕ):ℝ≥0∞)*(q.factorial:ℝ≥0∞)⁻¹≠⊤ := by
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero q))
    have h := ENNReal.toReal_mono hFin hBad
    simpa [ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv] using h
  have hF (i : Fin d) : Measurable (f i) :=
    (measurable_activePassiveBrace i _ _ _ (measurable_routedBraceScore ..)
      (measurable_routedBraceScore ..) (measurable_routedBraceScore ..)).comp
        (Measurable.of_eval (fun _=>measurable_pi_apply _))
  have hBit (e : Call Root g os B) (u : ℝ) (y : Fin d→ℝ) :
      routedBraceScore ban num q e u y=0 ∨ routedBraceScore ban num q e u y=1 := by
    unfold routedBraceScore
    cases routedBraceBit ban num q e u y <;> simp [pathBoolWeight]
  have hAbs (i : Fin d) (x : ScopeKeys g os B ban Bool→ℝ) : |f i x|≤1 :=
    active_passive_brace_abs_one i _ _ _ _ (hBit a t₀) (hBit b t₁) (hBit c t₂)
  have hLocal (i : Fin d) : |(∫ x,f i x ∂μ)-(∫ x,clean.indicator (f i) x ∂μ)|≤(μ bad).toReal := by
    refine integral_signed_discard_by_outer_mass μ (f i) (hF i) (hAbs i) clean bad
      (measurableSet_actualEffectiveInitialGuard ..) ?_
    filter_upwards [PriorityClockLaw.ae_injective (I:=ScopeKeys g os B ban Bool) clockMeasure,
      iid_clock_coordinates_unit (I:=ScopeKeys g os B ban Bool)] with x hx hBox hOutside _
    have hU (z : ScopeKeys g os B ban Bool) : x z∈Icc (0:ℝ) 1 := ⟨(hBox z).1.le,(hBox z).2⟩
    by_cases hRA : ∀ s : EffectiveScopedBase g os B ban→Bool,
        ¬RawReach (fun z=>x (key z,s (key z))) cat next q (.inl a) t₀
    · have hRB : ¬∀ s : EffectiveScopedBase g os B ban→Bool,
          ¬RawReach (fun z=>x (key z,s (key z))) cat next q (.inl b) t₁ :=
        fun hh=>hOutside ⟨hx,hU,hRA,hh⟩
      push Not at hRB
      obtain ⟨s,hs⟩ := hRB
      exact ⟨1,s,hs⟩
    · push Not at hRA
      obtain ⟨s,hs⟩ := hRA
      exact ⟨0,s,hs⟩
  have hZ (i : Fin d) (hi : i∉I) : f i=0 := by
    funext x
    change f i x=0
    by_contra h
    have hP := nonzero_effective_brace_pivot_in_possible_catalogue_keys ban num i q a b c
      t₀ t₁ t₂ (ordinalMasterTape num x) h
    exact hi (Finset.mem_map.mpr ⟨num.symm i,hP,num.apply_symm_apply i⟩)
  have hCount : (I.card:ℝ)≤(3*(row:ℝ)+1)^q := by
    have hCW (u : RealRoutedEffectiveCall Root g os ban B) (hu : routedSupportedCall ban u) :
        (cat u).toFinset.card≤3*row := by
      have hh := actual_effective_routed_catalogue_width ban row hw hV hW hX u hu
      convert hh using 2
      ext j
      simp only [List.mem_toFinset,cat]
    have hh := possible_branch_keys_card cat next key (routedSupportedCall ban) (3*row)
      (fun _ z _=>actual_routed_child_remains_supported ban z) hCW q (.inl a) hA
    change K.card+1≤_ at hh
    rw [Finset.card_map]
    exact_mod_cast (show K.card≤(3*row+1)^q by omega)
  calc
    _ = ∑ i∈I,|(∫ x,f i x ∂μ)-(∫ x,clean.indicator (f i) x ∂μ)| := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      rw [hZ i hi]
      simp only [show (0 : (ScopeKeys g os B ban Bool→ℝ)→ℝ)=fun _=>0 from rfl,
        Set.indicator_zero,integral_zero,sub_self,abs_zero]
    _ ≤ ∑ _∈I,(μ bad).toReal := Finset.sum_le_sum (fun i _=>hLocal i)
    _ = (I.card:ℝ)*(μ bad).toReal := by simp
    _ ≤ _ := mul_le_mul hCount hMass ENNReal.toReal_nonneg (by positivity)

end
end JSP960.TrueFourCycle
