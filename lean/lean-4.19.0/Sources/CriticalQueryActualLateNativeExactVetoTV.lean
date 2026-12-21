module

public import CriticalQueryActualLateNativeDropVeto
public import CriticalQueryActualLateNativeCliqueMaskRestriction
@[expose] public section

/-! The triangle veto is a visible event on the full labelled graph.
Discarding the unused reference bits loses none of its TV cost. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

def nativeAdjacencyTriangleVeto (k : ℕ) (E : Finset (Fin k×Fin k)) : Prop :=
  let R : Finset (Fin k) := univ
  nativeVisibleMaskGood R (R.powersetCard 2) (nativeAdjacencyMaskProjection (R.powersetCard 2) E)

theorem native_adjacency_triangle_veto_is_exact (k : ℕ) (w : Finset (Fin k)→Bool) :
    let R : Finset (Fin k) := univ
    nativeAdjacencyTriangleVeto k (literalInducedPairs (referenceRosterGraph R w) R) ↔
      erTriangleFree R w := by
  intro R
  let M := R.powersetCard 2
  have hBits := native_adjacency_mask_ref_bits_exact k M Subset.rfl w
  have hv := native_visible_constraints_independent_of_hidden R M (fun e=>w e.val) (fun e=>w e.val)
  rw [native_visible_clique_triangle_roster R R Subset.rfl] at hv
  have hFull : nativeMaskedFill M (fun e=>w e.val) (fun e=>w e.val)=w := by
    funext e
    unfold nativeMaskedFill
    split <;> rfl
  rw [hFull] at hv
  change nativeVisibleMaskGood R M (nativeAdjacencyMaskProjection M
    (literalInducedPairs (referenceRosterGraph R w) R)) ↔ _
  rwa [hBits]

set_option maxHeartbeats 1800000 in
theorem native_tf_to_plain_er_tv_exact (k : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1) :
    halfMassL1 (nativeERResidualOrdinalLaw k q hq h1) (nativeERPlainOrdinalLaw k q hq h1)=
      1-eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le)
        (erTriangleFree (univ : Finset (Fin k))) := by
  let R : Finset (Fin k) := univ
  let P := bitField (E:=Finset (Fin k)) q hq.le h1.le
  let A := erTriangleFree R
  let read (y : Finset (Fin k)→Bool) := literalInducedPairs (referenceRosterGraph R y) R
  let U := nativeERResidualOrdinalLaw k q hq h1
  let V := nativeERPlainOrdinalLaw k q hq h1
  let D := nativeAdjacencyTriangleVeto k
  have hA : 0<eventProb P A := eventProb_of_positive_atom _ _ (fun _=>false)
    (reference_zero_bits_triangle_free R) (er_bit_atom_positive hq h1 _)
  have hC : criticalReferenceTFLaw R q hq h1=nativeConditionalFiniteLaw P A hA := rfl
  have hCond := native_conditioning_half_l1_exact P A hA
  have hTotal := probability_compl_sum P A
  change eventProb P A+eventProb P (fun x=>¬A x)=1 at hTotal
  have hf : D ∘ read=A := funext (fun w=>propext (native_adjacency_triangle_veto_is_exact k w))
  have hP : eventProb V D=eventProb P A := by
    change eventProb (mapLaw P read) D=_
    rw [native_eventProb_mapLaw_pullback,hf]
  have hU : eventProb U D=1 := by
    change eventProb (mapLaw (criticalReferenceTFLaw R q hq h1) read) D=_
    rw [native_eventProb_mapLaw_pullback,hf,hC,native_conditioned_eventProb_ratio]
    rw [show (fun x=>A x∧A x)=A by funext x; exact propext ⟨And.left,fun hx=>⟨hx,hx⟩⟩,div_self hA.ne']
  apply le_antisymm
  · have h1' : halfMassL1 V U≤1-eventProb P A := by
      change halfMassL1 (mapLaw P read) (mapLaw (criticalReferenceTFLaw R q hq h1) read)≤_
      rw [hC]
      exact (halfMassL1_mapLaw_contraction _ _ _).trans (by linarith only [hCond,hTotal])
    unfold halfMassL1 at *
    simpa only [abs_sub_comm (a:=V.mass _)] using h1'
  · let F : Finset (Finset (Fin k×Fin k)) := @Finset.filter _ D (Classical.decPred D) univ
    have h := eventTV_of_halfMassL1 U V F
    have h' : |eventProb U D-eventProb V D|≤halfMassL1 U V := by
      simpa only [F,eventProb,sum_filter] using h
    rw [hU,hP] at h'
    exact (le_abs_self _).trans h'

#print axioms native_tf_to_plain_er_tv_exact
end
end JSP960.CriticalQuery.FixedSample

