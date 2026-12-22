module

public import CriticalQueryActualLateReferenceCanonicalRemainder
public import CriticalQueryActualLateFiniteSpliceReadout
public import CriticalQueryActualLateFinalTVInterface
@[expose] public section

/-! Concrete residual laws for the assembly theorem: sample actual
host hole with its exact quota, then put it into independently random
canonical coordinates. The target is finite ER with the *same* quota
and same q, conditioned on no triangles. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def criticalReferenceTFLaw (R : Finset V) (q : ℝ) (hq : 0<q) (hq' : q<1) :
    FiniteLaw (Finset V→Bool) where
  mass := tiltedMass (bitField (E:=Finset V) q hq.le hq'.le) (vetoWeight (erTriangleFree R))
  nonneg x := by
    apply tiltedMass_nonneg _ _ (fun _=>by unfold vetoWeight; split <;> norm_num) _ x
    rw [mean_vetoWeight]
    exact eventProb_of_positive_atom _ _ (fun _=>false) (reference_zero_bits_triangle_free R)
      (er_bit_atom_positive hq hq' _)
  total := by
    apply tiltedMass_sum
    rw [mean_vetoWeight]
    exact (eventProb_of_positive_atom _ _ (fun _=>false) (reference_zero_bits_triangle_free R)
      (er_bit_atom_positive hq hq' _)).ne'

def nativeOrdinalSamplePairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (d : V) (S : Finset V) : Finset (Fin k×Fin k) :=
  readEnumerationPairs (fun i : Fin k=>S.toList.getD i.val d) (literalInducedPairs G S)

def nativeHostHoleOrdinalLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (hk : k≤U.card) (d : V) : FiniteLaw (Finset (Fin k×Fin k)) :=
  mapLaw (retainedSliceLaw U k hk) (nativeOrdinalSamplePairs G k d)

def nativeHostHoleLabelledLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (hk : k≤U.card) (d : V) : FiniteLaw (Finset (Fin k×Fin k)) :=
  applyFiniteRandomKernel (nativeHostHoleOrdinalLaw G U k hk d) uniformlyRelabelPairs

def nativeERResidualOrdinalLaw (k : ℕ) (q : ℝ) (hq : 0<q) (hq' : q<1) :
    FiniteLaw (Finset (Fin k×Fin k)) :=
  mapLaw (criticalReferenceTFLaw (univ : Finset (Fin k)) q hq hq')
    (fun y=>literalInducedPairs (referenceRosterGraph (univ : Finset (Fin k)) y) univ)

def nativeERResidualLabelledLaw (k : ℕ) (q : ℝ) (hq : 0<q) (hq' : q<1) :
    FiniteLaw (Finset (Fin k×Fin k)) :=
  applyFiniteRandomKernel (nativeERResidualOrdinalLaw k q hq hq') uniformlyRelabelPairs

theorem native_er_residual_ordinal_exact_mass (k : ℕ) (q : ℝ) (hq : 0<q) (hq' : q<1)
    (F : Finset (Finset (Fin k×Fin k))) :
    ∑ x∈F,(nativeERResidualOrdinalLaw k q hq hq').mass x=
      let U : Finset (Fin k) := univ
      let p := bitField (E:=Finset (Fin k)) q hq.le hq'.le
      eventProb p (fun x=>erTriangleFree U x ∧ literalInducedPairs (referenceRosterGraph U x) U∈F)/
        eventProb p (erTriangleFree U) := by
  unfold nativeERResidualOrdinalLaw mapLaw
  rw [eventMass_pushMass]
  unfold criticalReferenceTFLaw
  exact masked_tilted_event_probability _ _ _

theorem native_host_hole_labelled_default_invariant (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (hk : k≤U.card) (d d' : V) :
    nativeHostHoleLabelledLaw G U k hk d=nativeHostHoleLabelledLaw G U k hk d' := by
  classical
  have he : nativeHostHoleOrdinalLaw G U k hk d=nativeHostHoleOrdinalLaw G U k hk d' := by
    unfold nativeHostHoleOrdinalLaw
    apply finite_law_eq_of_path_means
    intro f
    rw [pathMean_mapLaw,pathMean_mapLaw]
    unfold pathMean
    apply sum_congr rfl
    intro S _
    by_cases hPos : 0<(retainedSliceLaw U k hk).mass S
    · have hh : S∈U.powersetCard k := by
        by_contra hbad
        have h0 : (retainedSliceLaw U k hk).mass S=0 := by unfold retainedSliceLaw; exact ite_eq_right hbad
        linarith
      have hlen : S.toList.length=k := by rw [length_toList,(mem_powersetCard.mp hh).2]
      have hf : (fun i : Fin k=>S.toList.getD i.val d)=(fun i : Fin k=>S.toList.getD i.val d') := by
        funext i
        have hi : i.val<S.toList.length := by rw [hlen]; exact i.isLt
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
      simp only [Function.comp_apply]
      unfold nativeOrdinalSamplePairs
      rw [hf]
    · rw [show (retainedSliceLaw U k hk).mass S=0 from le_antisymm (not_lt.mp hPos) ((retainedSliceLaw U k hk).nonneg S)]
      simp
  unfold nativeHostHoleLabelledLaw
  rw [he]

#print axioms native_er_residual_ordinal_exact_mass
#print axioms native_host_hole_labelled_default_invariant
end
end JSP960.CriticalQuery.FixedSample
