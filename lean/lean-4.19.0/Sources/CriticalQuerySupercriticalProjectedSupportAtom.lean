module

public import CriticalQuerySupercriticalProjectedSupport
public import CriticalQuerySupercriticalReferenceAtoms
@[expose] public section

/-! Relative atom cost for a filtered report: only its positive edge
requirements are used, and the hidden boundary is never enumerated. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

set_option maxHeartbeats 2150000 in
theorem native_projected_tf_positive_atom (k L : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (ζ : ℝ) (hζ : 0<ζ)
    (hZ : ζ≤eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le)
      (erTriangleFree (univ : Finset (Fin k))))
    (select : Finset (Fin k×Fin k)→Finset (Fin k))
    (B : Finset (Fin k)×Finset (Fin k×Fin k)) (hB : L≤(nativeCanvasPositivePairs k B.2).card) :
    (mapLaw (nativeERResidualOrdinalLaw k q hq h1) (nativePositionInducedReport k select)).mass B≤q^L/ζ := by
  let R : Finset (Fin k) := univ
  let p := bitField (E:=Finset (Fin k)) q hq.le h1.le
  let S := nativeCanvasPositivePairs k B.2
  let f := nativePositionInducedReport k select
  let F := (univ : Finset (Finset (Fin k×Fin k))).filter (fun y=>f y=B)
  have hPin (w : Finset (Fin k)→Bool) (hw : nativeRawERPairs k w∈F) :
      allPresent S w := by
    intro e he
    have hEq := (mem_filter.mp hw).2
    have hSub : B.2⊆nativeRawERPairs k w := by
      rw [←hEq]
      exact filter_subset _ _
    have hh : e∈nativeCanvasPositivePairs k (nativeRawERPairs k w) := by
      obtain ⟨hCard,a,b,heq,hp⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hCard,a,b,heq,hSub hp⟩
    rw [native_raw_er_canvas_positive_exact] at hh
    exact (mem_filter.mp hh).2
  have hm : eventProb p (fun w=>erTriangleFree R w ∧ nativeRawERPairs k w∈F)≤q^S.card := by
    rw [←eventProb_all_present (q:=q) (hp:=hq.le) (hq:=h1.le) S]
    exact eventProb_mono _ _ _ (fun y hy=>hPin y hy.2)
  have hMass : (mapLaw (nativeERResidualOrdinalLaw k q hq h1) f).mass B=
      ∑ y∈F,(nativeERResidualOrdinalLaw k q hq h1).mass y := by
    unfold mapLaw pushMass F
    rw [sum_filter]
  rw [hMass,native_er_residual_ordinal_exact_mass k q hq h1 F]
  change eventProb p (fun w=>erTriangleFree R w ∧ nativeRawERPairs k w∈F)/
    eventProb p (erTriangleFree R)≤_
  exact (div_le_div_of_nonneg_right (hm.trans (pow_le_pow_of_le_one hq.le h1.le hB))
    (hζ.le.trans hZ)).trans (div_le_div_of_nonneg_left (pow_nonneg hq.le _) hζ hZ)

#print axioms native_projected_tf_positive_atom
end
end JSP960.CriticalQuery.FixedSample

