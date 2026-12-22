module

public import TrueFourCycleNativeTetraGreedyTape
public import TrueFourCycleNativeDeclaredBraceTelescope
public import TrueFourCycleNativePreStableConeCovariance
public import TrueFourCycleEffectiveCovarianceMismatch
public import TrueFourCycleEffectiveMappedPathCovariance
@[expose] public section

/-! The three native tetra reads share the measured six-port pack.
The passive root is *not* independent of the active pair here.
This compares the exact covariance Cov(F0,F1*F2) only after
summing the logical pivots, and pays a common raw-depth event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m dOrd : ℕ}

abbrev TetraGreedyTape := (Fin 3→ℝ)×(TetraPortKey→ℝ)

theorem packed_tetra_read_measurable (i : Fin 3) (t : ℝ) :
    Measurable (fun z : TetraGreedyTape=>packedTetraRead z.1 z.2 i t) := by
  classical
  let S := {z : TetraGreedyTape|t<z.2 (.inl i)∧
    ¬(winsGate tetraGreedyResources z.1 z.2 i∧z.1 i<t)}
  have hMark (j : Fin 3) : Measurable (fun z : TetraGreedyTape=>z.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hDeath (e : TetraPortKey) : Measurable (fun z : TetraGreedyTape=>z.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have hLive (j : Fin 3) : MeasurableSet {z : TetraGreedyTape|liveGate tetraGreedyResources z.1 z.2 j} := by
    unfold liveGate
    have he : {z : TetraGreedyTape|∀ e∈tetraGreedyResources j,z.1 j<z.2 e} =
        ⋂ e : ↑(tetraGreedyResources j),{z : TetraGreedyTape|z.1 j<z.2 e.val} := by
      ext z; simp
    rw [he]
    exact MeasurableSet.iInter (fun e=>measurableSet_lt (hMark j) (hDeath e.val))
  have hWin : MeasurableSet {z : TetraGreedyTape|winsGate tetraGreedyResources z.1 z.2 i} := by
    have hEq : {z : TetraGreedyTape|winsGate tetraGreedyResources z.1 z.2 i} =
        {z : TetraGreedyTape|liveGate tetraGreedyResources z.1 z.2 i} ∩
        ⋂ j,({z : TetraGreedyTape|liveGate tetraGreedyResources z.1 z.2 j}ᶜ ∪
          {z : TetraGreedyTape|z.1 i≤z.1 j}) := by
      ext z; simp [winsGate,imp_iff_not_or]
    rw [hEq]
    exact (hLive i).inter (MeasurableSet.iInter (fun j=>
      (hLive j).compl.union (measurableSet_le (hMark i) (hMark j))))
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (hDeath (.inl i))).inter
      (hWin.inter (measurableSet_lt (hMark i) measurable_const)).compl
  have hEq : (fun z : TetraGreedyTape=>packedTetraRead z.1 z.2 i t)=effectiveProbeEventWeight S := by
    funext z
    unfold packedTetraRead
    refine effective_bool_eq_event_weight S z _ ?_
    exact ⟨fun h=>decide_eq_true h,fun h=>of_decide_eq_true h⟩
  rw [hEq]
  exact effective_event_weight_measurable hS

def tetraPackedActivePassive (D : Measure TetraGreedyTape) (j : Fin 3→Fin 3) (t : Fin 3→ℝ) : ℝ :=
  let f (i : Fin 3) (z : TetraGreedyTape) := packedTetraRead z.1 z.2 (j i) (t i)
  (∫ z,f 0 z*(f 1 z*f 2 z) ∂D)-(∫ z,f 0 z ∂D)*(∫ z,f 1 z*f 2 z ∂D)

def nativeTetraEffectiveDepthBad (R : NativeDisabledTetraRoles g os ban) (a : ℕ) :
    Set (EffectiveScopedBase g os B ban→ℝ) :=
  {x | ∃ e : TetraPortKey,RawReach (effectivePortClock ban x (R.ports e)) catalog nextCall a
    (outsideSingleCall ban B (R.ports e)) 2}

theorem native_tetra_private_depth_bad_le
    (R : NativeDisabledTetraRoles g os ban) (a row : ℕ)
    (hV : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hX : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hV).offers e).card≤row) :
    (PriorityClockLaw.clockMeasure clockMeasure) (nativeTetraEffectiveDepthBad (B:=B) R a)≤
      ((6*(3*row)^a : ℕ):ℝ≥0∞)*(a.factorial:ℝ≥0∞)⁻¹ := by
  classical
  let e : Fin 6≃TetraPortKey := Fintype.equivOfCardEq (by simp [TetraPortKey])
  have h := actual_effective_ports_private_raw_tail (B:=B) ban row hV hX
    (fun j=>R.ports (e j)) a
  apply (measure_mono _).trans h
  rintro x ⟨p,hp⟩
  exact ⟨e.symm p,by simpa only [e.apply_symm_apply] using hp⟩

set_option maxHeartbeats 22000000 in
theorem actual_tetra_effective_pivots_full_packed_bound [Fintype Root]
    (R : NativeDisabledTetraRoles g os ban) (hinit : ∀ U∈os,Eligible g U)
    (j : Equiv.Perm (Fin 3))
    (d q : ℕ) (hq : d+4≤q) (tag : Fin 3→Root) (t : Fin 3→ℝ) (ht : ∀ i,t i≤1)
    (phys : OfferType os≃Fin m) (ord : EffectiveScopedBase g os B ban≃Fin dOrd) :
    let r (i : Fin 3) := rootCall (os:=os) (L:=B) (tag i) {R.ports (.inl (j i))}
    let W : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let P : Measure (EffectiveScopedBase g os B ban→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let D : Measure TetraGreedyTape := (Measure.pi (fun _ : Fin 3=>clockMeasure)).prod
      (Measure.pi fun e : TetraPortKey=>nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (R.ports e))
    |(1/2:ℝ)*(∑ u,∫ x,declaredEffectiveCoreBrace ban phys ord q r t u x ∂W) -
       tetraPackedActivePassive D j t|≤ 4*(P (nativeTetraEffectiveDepthBad (B:=B) R (d+1))).toReal := by
  classical
  intro r W P D
  let I := EffectiveScopedBase g os B ban
  let cut := nativeTetraEffectiveDepthBad (B:=B) R (d+1)
  let pack := nativeTetraGreedyPack (B:=B) R d
  let F (i : Fin 3) (x : I→ℝ) := nativeEffectivePathRead ban q (r i) (t i) x
  let eval (i : Fin 3) (z : TetraGreedyTape) := packedTetraRead z.1 z.2 (j i) (t i)
  let G (i : Fin 3) (x : I→ℝ) := eval i (pack x)
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure P := by unfold P PriorityClockLaw.clockMeasure; infer_instance
  have hPack : MeasurePreserving pack P D := native_tetra_greedy_pack_preserves R d
  have hAgree : ∀ᵐ x ∂P,x∉cut→∀ i,F i x=G i x := by
    have hh := native_tetra_bits_equal_packed_off_raw_depth_failure (B:=B) R hinit d q hq
      (tag∘j.symm) (t∘j.symm) (fun i=>ht (j.symm i))
    filter_upwards [hh] with x h hout i
    have he := h (fun e he=>hout ⟨e,he⟩) (j i)
    simpa [F,G,eval,r,pack] using he
  have mF (i : Fin 3) : Measurable (F i) :=
    native_effective_path_read_measurable ban q (r i) (t i)
  have mE (i : Fin 3) : Measurable (eval i) := packed_tetra_read_measurable (j i) (t i)
  have mG (i : Fin 3) : Measurable (G i) := (mE i).comp hPack.measurable
  have hF (i : Fin 3) (x : I→ℝ) : F i x∈Icc (0:ℝ) 1 :=
    native_effective_path_read_unit ban q (r i) (t i) x
  have hG (i : Fin 3) (x : I→ℝ) : G i x∈Icc (0:ℝ) 1 := by
    unfold G eval packedTetraRead pathBoolWeight
    split <;> simp
  have hProd {a b : ℝ} (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) : a*b∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1,((mul_le_of_le_one_left hb.1 ha.2).trans hb.2)⟩
  have hM := effective_bounded_covariance_mismatch P (F 0) (fun x=>F 1 x*F 2 x)
    (G 0) (fun x=>G 1 x*G 2 x) (mF 0) ((mF 1).mul (mF 2))
    (mG 0) ((mG 1).mul (mG 2)) (hF 0) (fun x=>hProd (hF 1 x) (hF 2 x))
    (hG 0) (fun x=>hProd (hG 1 x) (hG 2 x))
  have hBad0 : P {x|F 0 x≠G 0 x}≤P cut := by
    apply measure_mono_ae
    filter_upwards [hAgree] with x hx hh
    change F 0 x≠G 0 x at hh
    by_cases h : x∈cut
    · exact h
    · exact False.elim (hh (hx h 0))
  have hBad12 : P {x|F 1 x*F 2 x≠G 1 x*G 2 x}≤P cut := by
    apply measure_mono_ae
    filter_upwards [hAgree] with x hx hh
    change F 1 x*F 2 x≠G 1 x*G 2 x at hh
    by_cases h : x∈cut
    · exact h
    · exact False.elim (hh (by rw [hx h 1,hx h 2]))
  have hC := declared_effective_brace_sum_is_native_covariance ban phys ord q r t
  have hL := effective_integral_under_measure_preserving hPack (eval 0) (mE 0)
  have hR := effective_integral_under_measure_preserving hPack (fun z=>eval 1 z*eval 2 z)
    ((mE 1).mul (mE 2))
  have hAll := effective_integral_under_measure_preserving hPack
    (fun z=>eval 0 z*(eval 1 z*eval 2 z)) ((mE 0).mul ((mE 1).mul (mE 2)))
  rw [hC]
  unfold tetraPackedActivePassive
  change |((∫ x,F 0 x*(F 1 x*F 2 x) ∂P)-(∫ x,F 0 x ∂P)*(∫ x,F 1 x*F 2 x ∂P)) -
    ((∫ z,eval 0 z*(eval 1 z*eval 2 z) ∂D)-(∫ z,eval 0 z ∂D)*(∫ z,eval 1 z*eval 2 z ∂D))|≤_
  rw [←hL,←hR,←hAll]
  have hB0 := ENNReal.toReal_mono (measure_ne_top P cut) hBad0
  have hB12 := ENNReal.toReal_mono (measure_ne_top P cut) hBad12
  exact hM.trans (by change _≤4*(P cut).toReal; linarith)

end
end JSP960.TrueFourCycle
