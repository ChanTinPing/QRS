module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualChordWitness
public import TrueFourCycleEffectiveSignedResourceProxyPathUniformWordAmplitude
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

abbrev EffectiveProxyNoninducedOccupiedWord
    (g : Graph) (k : ℕ) (D : ℝ) (hSort : ∀ e∈g.toFinset,e.1<e.2) :=
  {z : effectivePhysicalClosedPath g k D // ¬effectiveProxyWordInduced z.1 hSort z.2.val}

private theorem effective_proxy_sum_embedded_indicator
    {X Y : Type} [Fintype X] [Fintype Y] (ι : X↪Y) (I : Y→ℝ)
    (hI : ∀ y,0≤I y) (hLive : ∀ x,I (ι x)=1)
    {K : ℝ} (hK : 0≤K) (f : X→ℝ) (hF : ∀ x,|f x|≤K) :
    (∑ x,|f x|) ≤ K*∑ y,I y := by
  rw [mul_sum]
  calc
    _ ≤ ∑ x,K*I (ι x) := sum_le_sum fun x _=>by rw [hLive,mul_one]; exact hF x
    _ = ∑ y∈(univ : Finset X).map ι,K*I y := (Finset.sum_map (Finset.univ : Finset X) ι (fun y=>K*I y)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _=>mul_nonneg hK (hI y))

set_option maxHeartbeats 7500000 in
/-- One chosen true extra chord per rejected simple word. Chord
orientation does not introduce more words; the underlying
wheel is an injective label record. -/
theorem effective_proxy_noninduced_word_charge
    (N k : ℕ) (g : Graph) (D : ℝ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<N)
    {K : ℝ} (hK : 0≤K)
    (f : EffectiveProxyNoninducedOccupiedWord g k D hSort→ℝ)
    (hF : ∀ z,|f z|≤K) :
    (∑ z,|f z|)≤K*effectiveCountChordedWheels N k g := by
  classical
  let X := EffectiveProxyNoninducedOccupiedWord g k D hSort
  let wheel := effectivePhysicalClosedPathWheel N k g D hSort hN
  choose c hC using fun x : X=>
    effective_proxy_actual_noninduced_closed_word_chord N k g D hSort hN x.val x.property
  let F (x : X) : effectiveWheelChordRoster N k := (wheel x.val,c x)
  have hInj : Function.Injective F := fun _ _ h=>Subtype.ext
    (effective_physical_closed_path_wheel_injective N k g D hSort hN (congrArg Prod.fst h))
  let ι : X↪effectiveWheelChordRoster N k := ⟨F,hInj⟩
  have hLive (x : X) : hostSeedIndicator (effectiveWheelChordEdges (ι x)) g=1 := by
    have hE : effectiveWheelChordEdges (ι x)⊆g.toFinset := by
      intro e he
      unfold effectiveWheelChordEdges at he
      rcases Finset.mem_insert.mp he with h|h
      · rw [h]
        exact List.mem_toFinset.mpr (hC x)
      · exact List.mem_toFinset.mpr
          (effective_physical_closed_path_wheel_live N k g D hSort hN x.val e h)
    rw [hostSeedIndicator,ite_eq_left (fun e he => List.mem_toFinset.mp (hE he))]
  refine effective_proxy_sum_embedded_indicator ι
    (fun w=>hostSeedIndicator (effectiveWheelChordEdges w) g) ?_ hLive hK f hF
  intro w
  dsimp only [hostSeedIndicator]
  split <;> norm_num

/-- A uniform envelope for the whole simple-but-noninduced term,
valid also for the unsigned separate positive probe bills. The
weight inputs are on the single common host field, not on
invented non-induced native configurations. -/
theorem effective_proxy_actual_occupied_chord_positive_bill
    (N k : ℕ) (g : Graph) {D : ℝ} (hD : 0<D)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<N)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hUpper : ∀ e z,z∈Icc (0:ℝ) 1 → offLifetimeTail (law e) z≤2*effectiveProxySafeProfile D z)
    {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) :
    let ν (z : EffectiveProxyNoninducedOccupiedWord g k D hSort) :=
      effectiveLabelPathLifetimes z.val.2.val (fun x=>law x.val)
        (effectiveProxyFullRimLaw g z.val.1 law)
    let μ := fun _ : Fin (k+2)=>clockMeasure
    (∑ z,(effectiveProxyPositiveMainBill μ (ν z) t s+
      effectiveProxyIndepOverlapBill μ (ν z) t s))≤
      (8*(1+2*D)^129)*(D⁻¹)^(k+2)*effectiveCountChordedWheels N k g := by
  classical
  intro ν μ
  let f z := effectiveProxyPositiveMainBill μ (ν z) t s+
    effectiveProxyIndepOverlapBill μ (ν z) t s
  have hNN (z) : 0≤f z := by
    unfold f effectiveProxyPositiveMainBill effectiveProxyProbeProbability
      effectiveProxyIndepOverlapBill
    apply add_nonneg
    · positivity
    · apply sum_nonneg
      intro k _
      apply sum_nonneg
      intro l _
      split <;> positivity
  change (∑ z,f z)≤_
  have hSum : (∑ z,f z)=∑ z,|f z| :=
    sum_congr rfl (fun z _=>(abs_of_nonneg (hNN z)).symm)
  rw [hSum]
  apply effective_proxy_noninduced_word_charge N k g D hSort hN (by positivity : 0≤(8*(1+2*D)^129)*(D⁻¹)^(k+2)) f
  intro z
  rw [abs_of_nonneg (hNN z)]
  let : ∀ x : effectivePhysicalSpoke g z.val.1,IsProbabilityMeasure (law x.val) :=
    fun x=>inferInstanceAs (IsProbabilityMeasure (law x.val))
  let : ∀ x y : effectivePhysicalSpoke g z.val.1,
      IsProbabilityMeasure (effectiveProxyFullRimLaw g z.val.1 law x y) :=
    fun x y=>effectiveProxyFullRimLaw_isProbability _ _ _ _ _
  let : ∀ i,IsProbabilityMeasure (ν z i) := fun i=>by unfold ν;infer_instance
  apply effective_proxy_uniform_positive_word_amplitude hD (ν z) ht hs
  intro i t' ht'
  cases i with
  | inl j =>
    exact hUpper _ _ ht'
  | inr j =>
    dsimp [ν,effectiveLabelPathLifetimes]
    unfold effectiveProxyFullRimLaw
    dsimp only
    split
    · exact hUpper _ _ ht'
    · rw [effective_proxy_absent_rim_law_zero ht'.1]
      unfold effectiveProxySafeProfile effectiveLinkPhysicalProfile
      positivity

#print axioms effective_proxy_actual_occupied_chord_positive_bill
end
end JSP960.TrueFourCycle
