module

public import CriticalQueryActualLateNativeMaskedProjectionTV
public import CriticalQueryActualLateNativeTunedAdjacency
@[expose] public section

/-! A deterministic set of queried unordered pairs is a projection of
the labelled block. Its iid reference retains just the triangles whose
three edges are all queried. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable Poissonization Filter JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

def nativeAdjacencyMaskProjection {k : ℕ} (M : Finset (Finset (Fin k)))
    (E : Finset (Fin k×Fin k)) : VisibleMaskBits M := by
  classical
  exact fun t=>decide (∃ u v : Fin k,u≠v ∧ ({u,v}:Finset (Fin k))=t.val ∧ (u,v)∈E)

theorem native_adjacency_mask_ref_bits_exact (k : ℕ) (M : Finset (Finset (Fin k)))
    (hM : M⊆(univ : Finset (Fin k)).powersetCard 2)
    (x : Finset (Fin k)→Bool) :
    let R : Finset (Fin k) := univ
    nativeAdjacencyMaskProjection M (literalInducedPairs (referenceRosterGraph R x) R)=fun e=>x e.val := by
  classical
  dsimp only
  funext t
  apply Bool.eq_iff_iff.mpr
  change decide (∃ u v : Fin k,u≠v ∧ ({u,v}:Finset (Fin k))=t.val ∧ (u,v)∈
    literalInducedPairs (referenceRosterGraph univ x) univ)=true ↔ x t.val=true
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,hne,he,hE⟩
    have h := (mem_filter.mp hE).2
    change u∈(univ : Finset (Fin k)) ∧ v∈(univ : Finset (Fin k)) ∧ u≠v ∧ x {u,v}=true at h
    rw [he] at h
    exact h.2.2.2
  · intro ht
    obtain ⟨u,v,hne,he⟩ := card_eq_two.mp (mem_powersetCard.mp (hM t.property)).2
    refine ⟨u,v,hne,he.symm,?_⟩
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,mem_univ _,mem_univ _,hne,?_⟩
    rwa [←he]

theorem native_tf_reference_adjacency_mask (k : ℕ) (M : Finset (Finset (Fin k)))
    (hM : M⊆(univ : Finset (Fin k)).powersetCard 2)
    (p R : ℝ) (hp : 0<p) (h1 : p<1) (hR : 3≤R) (hk : (k:ℝ)≤2*R)
    (hpU : p≤2/R) (hLarge : 3072/R≤Real.exp (-128)/2) :
    let S : Finset (Fin k) := univ
    let A := bitField (E:=↥M) p hp.le h1.le
    ∃ hA : 0<eventProb A (nativeVisibleMaskGood S M),
      EventTVBound (mapLaw (nativeERResidualOrdinalLaw k p hp h1) (nativeAdjacencyMaskProjection M)).mass
        (nativeVetoNormalizedLaw A (nativeVisibleMaskGood S M) hA).mass (Real.exp 128*√(22016/R)) := by
  dsimp only
  obtain ⟨hA,hTV⟩ := native_masked_reference_visible_tf_tv k M p R hp h1 hR hk hpU hLarge
  refine ⟨hA,?_⟩
  have hEq : mapLaw (nativeERResidualOrdinalLaw k p hp h1) (nativeAdjacencyMaskProjection M)=
      mapLaw (criticalReferenceTFLaw univ p hp h1) (fun x (e : ↥M)=>x e.val) := by
    unfold nativeERResidualOrdinalLaw
    rw [map_comp_law]
    congr 1
    funext x
    exact native_adjacency_mask_ref_bits_exact k M hM x
  rwa [hEq]

theorem native_triangle_free_mask_veto_is_iid
    (k : ℕ) (M : Finset (Finset (Fin k))) (p : ℝ) (hp : 0<p) (h1 : p<1)
    (hEmpty : maskedVisibleTriangleRoster (triangleRoster (univ : Finset (Fin k))) M=∅) :
    let A := bitField (E:=↥M) p hp.le h1.le
    ∀ hA : 0<eventProb A (nativeVisibleMaskGood (univ : Finset (Fin k)) M),
      nativeVetoNormalizedLaw A (nativeVisibleMaskGood (univ : Finset (Fin k)) M) hA=A := by
  dsimp only
  intro hA
  apply eqLaw_of_mass
  funext x
  have hf : nativeVisibleMaskGood (univ : Finset (Fin k)) M=(fun _=>True) := by
    funext w
    unfold nativeVisibleMaskGood
    rw [hEmpty]
    simp [avoids]
  change tiltedMass _ (vetoWeight (nativeVisibleMaskGood (univ : Finset (Fin k)) M)) x=_
  rw [hf]
  unfold tiltedMass
  rw [mean_vetoWeight,eventProb_true]
  simp [vetoWeight]

#print axioms native_tf_reference_adjacency_mask
#print axioms native_triangle_free_mask_veto_is_iid
end
end JSP960.CriticalQuery.FixedSample
