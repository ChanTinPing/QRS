module

public import CriticalQueryActualLateNativeReferenceSpliceMean
public import CriticalQueryActualLateNativeDisintegration
public import CriticalQueryActualLateNativeTrueCompletionTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeReferenceFullLabelledLaw (R : Finset V) (d : V) (q : ℝ) (hq : 0<q) (hq' : q<1) :
    FiniteLaw (Finset (Fin R.card×Fin R.card)) :=
  applyFiniteRandomKernel (criticalReferenceTFLaw R q hq hq')
    (fun x=>uniformlyRelabelPairs (nativeOrdinalSamplePairs (referenceRosterGraph R x) R.card d R))

theorem native_critical_event_positive_witness {X : Type*} [Fintype X]
    (P : FiniteLaw X) (A : X→Prop) (hA : 0<eventProb P A) : ∃ x,A x := by
  classical
  by_contra h
  push_neg at h
  have hh : A=(fun _=>False) := by funext x; exact propext (iff_false_intro (h x))
  rw [hh] at hA
  simp [eventProb] at hA

theorem native_conditional_mean_congr {X : Type*} [Fintype X] (P : FiniteLaw X)
    (A B : X→Prop) (h : A=B) (hA : 0<eventProb P A) (hB : 0<eventProb P B) :
    nativeConditionalFiniteLaw P A hA=nativeConditionalFiniteLaw P B hB := by subst B; rfl

theorem native_conditional_support {X : Type*} [Fintype X] (P : FiniteLaw X)
    (A : X→Prop) (hA : 0<eventProb P A) (x : X)
    (hx : 0<(nativeConditionalFiniteLaw P A hA).mass x) : A x := by
  classical
  by_contra hh
  unfold nativeConditionalFiniteLaw tiltedMass vetoWeight at hx
  simp [hh] at hx

set_option maxHeartbeats 3600000 in
theorem native_reference_labelled_adjacency_vs_completed_prefix
    (R : Finset V) (W K T : ℕ) (hW : R.card≤W+2) (hT : T≤R.card)
    (d : V) (q : ℝ) (hq : 0<q) (hq' : q<1) :
    let P := criticalReferenceTFLaw R q hq hq'
    let mark := fun x=>(refMacroCountPath R W T x,refMacroExactMarkPath R W T d x)
    let Q := mapLaw P mark
    let C := nativeFillClosedGraph R.card q hq hq' ∘ nativeVisibleClosedGraph W K T R.card
    EventTVBound (nativeReferenceFullLabelledLaw R d q hq hq').mass
      (applyFiniteRandomKernel Q C).mass (probability Q (fun a=>firstLateEmpty K T a.1=none)) := by
  classical
  dsimp only
  let P := criticalReferenceTFLaw R q hq hq'
  let p := bitField (E:=Finset V) q hq.le hq'.le
  let TF := erTriangleFree R
  let O := fun x=>firstLateEmpty K T (refMacroCountPath R W T x)
  let mark := fun x=>(refMacroCountPath R W T x,refMacroExactMarkPath R W T d x)
  let C := nativeFillClosedGraph R.card q hq hq' ∘ nativeVisibleClosedGraph W K T R.card
  let Q := mapLaw P mark
  intro EV
  let f := fun D=>if D∈EV then (1:ℝ) else 0
  let orig x := pathMean (uniformlyRelabelPairs (nativeOrdinalSamplePairs (referenceRosterGraph R x) R.card d R)) f
  let fill x := pathMean (C (mark x)) f
  let δ := fun x=>orig x-fill x
  have hA : 0<eventProb p TF :=
    eventProb_of_positive_atom p TF (fun _=>false) (reference_zero_bits_triangle_free R) (er_bit_atom_positive hq hq' _)
  have hCond : P=nativeConditionalFiniteLaw p TF hA := rfl
  have hSupport (x : Finset V→Bool) (hx : 0<P.mass x) : TF x :=
    native_conditional_support p TF hA x (hCond ▸ hx)
  have hTime (x : Finset V→Bool) (j : ℕ) (h : O x=some j) : j≤T := by
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (((first_late_empty_exact K T
      (refMacroCountPath R W T x)).2 j h).1)).1)
  have hFibreZero (j : ℕ) (hj : j≤T) :
      pathMean P (fun x=>if O x=some j then δ x else 0)=0 := by
    let S := fun x=>O x=some j∧TF x
    let key := fun x=>referenceActionTape R (fun _=>True) j x
    have hZero : pathMean p (fun x=>if S x then δ x else 0)=0 := by
      apply native_finite_key_conditional_zero p S key
      intro t ht
      obtain ⟨x,⟨hxStop,hxTF⟩,hxKey⟩ := native_critical_event_positive_witness p _ ht
      have hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j := hxStop
      obtain ⟨hPos,hM⟩ := native_reference_whole_graph_fibre_completion_mean R W K T j hW hj hT
        d x hxTF hStop q hq hq' f
      let A := fun y=>S y∧key y=t
      let B := fun y=>(key y=key x∧O y=some j)∧TF y
      have he : A=B := by
        funext y
        apply propext
        simp [A,B,S,hxKey,and_left_comm,and_assoc,and_comm]
      let P₀ := nativeConditionalFiniteLaw p A ht
      have hMeanOrig : pathMean P₀ orig=fill x := by
        have hw := native_conditional_mean_congr p A B he ht hPos
        unfold P₀
        rw [hw]
        exact hM
      have hMeanFill : pathMean P₀ fill=fill x := by
        rw [←finite_path_mean_const P₀ (fill x)]
        unfold pathMean
        apply sum_congr rfl
        intro y _
        by_cases hv : 0<P₀.mass y
        · have hY := native_conditional_support p A ht y hv
          obtain ⟨⟨hys,hyTF⟩,hyKey⟩ := hY
          have hEq : key y=key x := hyKey.trans hxKey.symm
          have hObs := native_reference_closed_graph_constant_on_first_empty_fibre R W K T j hW hj hT
            d y x hyTF hxTF hys hStop hEq
          unfold fill C mark
          rw [Function.comp_apply,Function.comp_apply,hObs]
        · have hh : P₀.mass y=0 := le_antisymm (not_lt.mp hv) (P₀.nonneg _)
          simp [hh]
      change pathMean P₀ (fun y=>orig y-fill y)=0
      have hSub : pathMean P₀ (fun y=>orig y-fill y)=pathMean P₀ orig-pathMean P₀ fill := by
        unfold pathMean
        rw [←sum_sub_distrib]
        apply sum_congr rfl
        intro y _
        ring
      rw [hSub,hMeanOrig,hMeanFill,sub_self]
    have hS := native_conditional_mean_scaled p TF hA (fun x=>if O x=some j then δ x else 0)
    rw [←hCond] at hS
    have he : (fun x=>if TF x then (if O x=some j then δ x else 0) else 0)=
        (fun x=>if S x then δ x else 0) := by
      funext x
      by_cases h : TF x <;> by_cases h' : O x=some j <;> simp [S,h,h']
    rw [he,hZero] at hS
    exact (mul_eq_zero.mp hS).resolve_left hA.ne'
  have hCharge := native_partition_total_variation_charge P O T hTime δ (fun _=>0)
    (fun x _ _=>by
      have hO := native_graph_event_mean_mem_unit
        (uniformlyRelabelPairs (nativeOrdinalSamplePairs (referenceRosterGraph R x) R.card d R)) EV
      have hF := native_graph_event_mean_mem_unit (C (mark x)) EV
      change orig x∈Set.Icc (0:ℝ) 1 at hO
      change fill x∈Set.Icc (0:ℝ) 1 at hF
      exact abs_le.mpr ⟨by unfold δ; linarith only [hO.1,hF.2],by unfold δ; linarith only [hO.2,hF.1]⟩)
    (fun j hj=>by rw [hFibreZero j hj,abs_zero])
  have hMiss : probability P (fun x=>O x=none)=probability Q (fun a=>firstLateEmpty K T a.1=none) := by
    rw [probability_eq_pathMean_indicator,probability_eq_pathMean_indicator]
    unfold Q
    rw [pathMean_mapLaw]
    apply congrArg (pathMean P)
    funext x
    unfold O mark
    simp only [Function.comp_apply]
  have hEq : pathMean (nativeReferenceFullLabelledLaw R d q hq hq') f-
      pathMean (applyFiniteRandomKernel Q C) f=pathMean P δ := by
    unfold nativeReferenceFullLabelledLaw
    rw [native_roll_closed_hole_mean,native_roll_closed_hole_mean]
    unfold Q
    rw [pathMean_mapLaw]
    change pathMean P orig-pathMean P fill=_
    unfold pathMean δ
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    ring
  change |(∑ B∈EV,(nativeReferenceFullLabelledLaw R d q hq hq').mass B)-
    (∑ B∈EV,(applyFiniteRandomKernel Q C).mass B)|≤_
  rw [native_graph_event_as_mean,native_graph_event_as_mean,hEq]
  simpa only [hMiss,sum_const_zero,add_zero] using hCharge

#print axioms native_reference_labelled_adjacency_vs_completed_prefix
end
end JSP960.CriticalQuery.FixedSample
