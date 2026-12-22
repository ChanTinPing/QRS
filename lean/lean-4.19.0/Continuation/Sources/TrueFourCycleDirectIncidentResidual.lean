module

public import TrueFourCycleDirectPhysicalUnion
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.FirstRead
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- A physical marginal may be read on any larger iid roster. -/
theorem raw_marginal_on_ambient (S K : Finset Offer) (hKS : K⊆S)
    (g : Graph) (e : Edge) (t : ℝ) :
    let μ : Measure (S→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    rawResourceMarginal K g e t =
      ∫ x,offSurvival K.toList (rosterClock S x) g e t ∂μ := by
  classical
  intro μ
  let j : K↪S := ⟨fun T=>⟨T.val,hKS T.property⟩,
    fun a b h=>Subtype.ext (congrArg (fun T : S => T.val) h)⟩
  have hM := clock_marginal_embedding clockMeasure j
  let f := fun x : K→ℝ=>offSurvival K.toList (rosterClock K x) g e t
  have hMeas : Measurable f := measurable_offSurvival_array K g e t
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have ha : ∀ᵐ x : S→ℝ ∂μ, f (x ∘ j)=offSurvival K.toList (rosterClock S x) g e t := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=S) clockMeasure] with x hi
    unfold f offSurvival
    have hEq : openedOrder K.toList (rosterClock K (x ∘ j)) t =
      openedOrder K.toList (rosterClock S x) t := by
      apply opened_order_equal_of_clocks_equal_on_roster _ _ _ _ (Finset.nodup_toList K)
      · intro A hA B hB he
        have ha := Finset.mem_toList.mp hA
        have hb := Finset.mem_toList.mp hB
        simp only [rosterClock,dite_eq_left ha,dite_eq_left hb,Function.comp_apply] at he
        exact congrArg Subtype.val (hi he)
      · intro T hT
        have ht := Finset.mem_toList.mp hT
        simp only [rosterClock,dite_eq_left ht,dite_eq_left (hKS ht),Function.comp_apply,j]
        rfl
    rw [hEq]
  calc
    _ = ∫ x,f (x ∘ j) ∂μ := by
      unfold rawResourceMarginal
      change (∫ x,f x ∂PriorityClockLaw.clockMeasure clockMeasure)=_
      rw [←hM.map_eq]
      exact integral_map_of_stronglyMeasurable hM.measurable hMeas.stronglyMeasurable
    _ = _ := integral_congr_ae ha

/-- Exact physical two-incident-face residual bound. Each mixed mean
has the same both-disabled background; no four independent queries. -/
theorem direct_actual_two_incident_residual (S : Finset Offer) (A B : Offer)
    (hA : A∈S) (hB : B∈S) (hne : A≠B) (g : Graph) (hg : g.Nodup)
    (e : Edge) (heA : e∈A.edges) (heB : e∈B.edges) {t : ℝ} (ht : t≤1) :
    let K := (S.erase A).erase B
    rawResourceMarginal K g e t-rawResourceMarginal S g e t ≤
      (∫ s in Ioc 0 t,rawGateMixedMean K A g e t s)+
      (∫ s in Ioc 0 t,rawGateMixedMean K B g e t s) := by
  classical
  intro K
  have hBA : B∈S.erase A := Finset.mem_erase.mpr ⟨hne.symm,hB⟩
  have hAB : A∈S.erase B := Finset.mem_erase.mpr ⟨hne,hA⟩
  have hK : (S.erase B).erase A = K := Finset.erase_right_comm
  have hRA := actual_single_gate_residual (S.erase B) A hAB g hg heA ht
  rw [hK] at hRA
  rw [← hRA, ← actual_single_gate_residual (S.erase A) B hBA g hg heB ht]
  let μ : Measure (S→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsFiniteMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let F (J : Finset Offer) (x : S→ℝ) := offSurvival J.toList (rosterClock S x) g e t
  have hi (J : Finset Offer) : Integrable (F J) μ :=
    integrable_scan_bit μ (measurable_scan_two_lists J.toList (rosterClock S)
      (fun _=>t) (fun _=>t) (measurable_rosterClock S) measurable_const measurable_const
      (fun L _=>pind (e∈(scan g L).1)))
  rw [raw_marginal_on_ambient S K (by intro j hj; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)),
    raw_marginal_on_ambient S (S.erase A) (Finset.erase_subset _ _),
    raw_marginal_on_ambient S (S.erase B) (Finset.erase_subset _ _)]
  change (∫ x,F K x ∂μ)-(∫ x,F S x ∂μ) ≤
    ((∫ x,F K x ∂μ)-(∫ x,F (S.erase B) x ∂μ))+
    ((∫ x,F K x ∂μ)-(∫ x,F (S.erase A) x ∂μ))
  rw [← integral_sub (hi K) (hi S), ← integral_sub (hi K) (hi (S.erase B)),
    ← integral_sub (hi K) (hi (S.erase A))]
  change (∫ x, (F K - F S) x ∂μ) ≤
    (∫ x, (F K - F (S.erase B)) x ∂μ) + (∫ x, (F K - F (S.erase A)) x ∂μ)
  rw [← integral_add ((hi K).sub (hi (S.erase B))) ((hi K).sub (hi (S.erase A)))]
  apply integral_mono_ae ((hi K).sub (hi S))
    (((hi K).sub (hi (S.erase B))).add ((hi K).sub (hi (S.erase A))))
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  filter_upwards [PriorityClockLaw.ae_injective (I:=S) clockMeasure] with x hx
  let p := rosterClock S x
  have hI : Set.InjOn p {U | U∈S.toList} := by
    intro U hU V hV h
    have hu := Finset.mem_toList.mp hU
    have hv := Finset.mem_toList.mp hV
    simp only [p,rosterClock,dite_eq_left hu,dite_eq_left hv] at h
    exact congrArg Subtype.val (hx h)
  have reorder (J : Finset Offer) (keep : Offer→Bool)
      (hJ : ∀ U,U∈J↔U∈S ∧ keep U=true) :
      openedOrder J.toList p t = (openedOrder S.toList p t).filter keep := by
    rw [←openedOrder_filter_roster _ _ _ _ (Finset.nodup_toList S) hI]
    apply direct_opened_order_eq_for_set _ _ _ _ (Finset.nodup_toList J)
      ((Finset.nodup_toList S).filter _)
    · intro U hu V hv he
      exact hI (Finset.mem_toList.mpr ((hJ _).mp (Finset.mem_toList.mp hu)).1)
        (Finset.mem_toList.mpr ((hJ _).mp (Finset.mem_toList.mp hv)).1) he
    · intro U
      simp only [Finset.mem_toList,List.mem_filter,hJ]
  have hOA := reorder (S.erase A) (fun U=>decide (U≠A)) (by intro U; simp [and_comm])
  have hOB := reorder (S.erase B) (fun U=>decide (U≠B)) (by intro U; simp [and_comm])
  have hOK := reorder K (fun U=>decide (U≠A ∧ U≠B)) (by intro U; simp [K]; tauto)
  change pind (e ∈ (scan g (openedOrder K.toList p t)).1) -
      pind (e ∈ (scan g (openedOrder S.toList p t)).1) ≤
    (pind (e ∈ (scan g (openedOrder K.toList p t)).1) -
      pind (e ∈ (scan g (openedOrder (S.erase B).toList p t)).1)) +
    (pind (e ∈ (scan g (openedOrder K.toList p t)).1) -
      pind (e ∈ (scan g (openedOrder (S.erase A).toList p t)).1))
  rw [hOA,hOB,hOK]
  have h := direct_incident_two_scan_budget g (openedOrder S.toList p t) hg A B hne e heA heB
  linarith

end
end JSP960.TrueFourCycle
