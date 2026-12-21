module


public import CriticalQueryActualLateNativeReferenceCycleOrbit
public import CriticalQueryTrueResidualForestAbsenceExponential
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

def referenceCycleMaskFamily (r m : ℕ) : Finset (Finset (Finset (Fin r))) :=
  (univ : Finset (Fin (m+1)↪Fin r)).image referenceCycleMasks

theorem reference_cycle_mask_family_card_scale (r m : ℕ) (hm : 3≤m+1) :
    2*(m+1)*(referenceCycleMaskFamily r m).card≤r^(m+1) := by
  classical
  let A := referenceCycleMaskFamily r m
  have hA (C : ↥A) : ∃ e : Fin (m+1)↪Fin r, referenceCycleMasks e=C.val := by
    obtain ⟨e,_,h⟩ := mem_image.mp C.property
    exact ⟨e,h⟩
  let E (C : ↥A) := Classical.choose (hA C)
  have hE (C : ↥A) : referenceCycleMasks (E C)=C.val := Classical.choose_spec (hA C)
  let f := fun w : (Bool×Fin (m+1))×↥A =>
    (referenceCycleOrder m w.1.1 w.1.2).toEmbedding.trans (E w.2)
  have hf : Function.Injective f := by
    rintro ⟨bs,C⟩ ⟨bt,D⟩ h
    have hCD : C=D := Subtype.ext (by
      have h' := congrArg referenceCycleMasks h
      change referenceCycleMasks ((referenceCycleOrder m bs.1 bs.2).toEmbedding.trans (E C))=
        referenceCycleMasks ((referenceCycleOrder m bt.1 bt.2).toEmbedding.trans (E D)) at h'
      rwa [reference_cycle_order_masks,reference_cycle_order_masks,hE,hE] at h')
    subst D
    exact Prod.ext (reference_cycle_order_injective hm (E C) h) rfl
  have h1 := Fintype.card_le_of_injective f hf
  have h2 := Fintype.card_le_of_injective (fun e : Fin (m+1)↪Fin r=>e.toFun)
    (fun f g hh=>Function.Embedding.ext fun k=>congrFun hh k)
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe,Fintype.card_fun] using
    h1.trans h2

def referenceAllCycleMaskFamily (r : ℕ) : Finset (Finset (Finset (Fin r))) :=
  ((range r).filter (fun m=>3≤m+1)).biUnion (referenceCycleMaskFamily r)

theorem reference_cycle_mask_family_mem_length {r m : ℕ} (hm : 3≤m+1)
    (A : Finset (Finset (Fin r))) (hA : A∈referenceCycleMaskFamily r m) : A.card=m+1 := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hA
  exact reference_cycle_mask_card hm e

theorem reference_all_cycle_mask_length {r : ℕ} (A : Finset (Finset (Fin r)))
    (hA : A∈referenceAllCycleMaskFamily r) : 3≤A.card := by
  obtain ⟨m,hm,hA⟩ := mem_biUnion.mp hA
  have h := (mem_filter.mp hm).2
  exact (reference_cycle_mask_family_mem_length h A hA).symm ▸ h

theorem reference_all_cycle_mask_acyclic {r : ℕ} (x : Finset (Fin r)→Bool)
    (h : avoids (fun A=>allPresent A) (referenceAllCycleMaskFamily r) x) :
    (referenceRosterGraph (univ : Finset (Fin r)) x).IsAcyclic := by
  by_contra hF
  obtain ⟨A,hA⟩ := native_nonforest_has_chordless_support _ hF
  obtain ⟨m,hm,e,hEdges,_,hV⟩ := hA
  have hmR : m<r := by
    have hR := card_le_univ A
    rw [←hV,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin,Fintype.card_fin] at hR
    omega
  have hM : referenceCycleMasks e∈referenceAllCycleMaskFamily r := by
    apply mem_biUnion.mpr
    exact ⟨m,mem_filter.mpr ⟨mem_range.mpr hmR,hm⟩,mem_image.mpr ⟨e,mem_univ _,rfl⟩⟩
  apply h _ hM
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact (hEdges i).2.2.2

theorem reference_all_cycle_absence_exponential (r : ℕ) (q : ℝ) (hq : 0≤q) (h1 : q<1) :
    let D := referenceAllCycleMaskFamily r
    let I := ∑ A∈D,q^A.card
    let J := ∑ A∈D,(q^A.card)^2/(1-q^A.card)
    Real.exp (-I-J)≤eventProb (bitField (E:=Finset (Fin r)) q hq h1.le)
      (fun x=>(referenceRosterGraph (univ : Finset (Fin r)) x).IsAcyclic) := by
  intro D I J
  have hA : ∀ A∈D,0<A.card := fun A hA=>lt_of_lt_of_le (by decide) (reference_all_cycle_mask_length A hA)
  have hD : ∀ A∈D,q^A.card<1 := fun A h=>pow_lt_one₀ hq h1 (Nat.ne_of_gt (hA A h))
  refine ((forest_absence_product_exponential D (fun A=>q^A.card) hD).1.trans
    (forest_bitfield_relative_janson D (fun A=>A) q hq h1 hA).1).trans ?_
  exact eventProb_mono _ _ _ (fun _ h=>reference_all_cycle_mask_acyclic _ h)

#print axioms reference_cycle_mask_family_card_scale
#print axioms reference_all_cycle_absence_exponential
end
end JSP960.CriticalQuery.FixedSample

