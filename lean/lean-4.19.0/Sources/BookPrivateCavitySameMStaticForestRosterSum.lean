module

public import BookPrivateCavitySameMStaticFrozenMarkedCover
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators

theorem finite_biUnion_weight_le {K T : Type*} [DecidableEq T]
    (S : Finset K) (W : K→Finset T) (f : T→ℝ) (h : ∀ t,0≤f t) :
    (∑ t∈S.biUnion W,f t)≤∑ k∈S,∑ t∈W k,f t := by
  classical
  let Q := S.sigma W
  have he : Q.image Sigma.snd=S.biUnion W := by
    ext x
    simp only [Q,Finset.mem_image,Finset.mem_sigma,Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨k,z⟩,⟨hk,hz⟩,rfl⟩
      exact ⟨k,hk,hz⟩
    · rintro ⟨k,hk,hz⟩
      exact ⟨⟨k,x⟩,⟨hk,hz⟩,rfl⟩
  rw [←he]
  exact (finset_sum_image_le_of_nonneg Q Sigma.snd f h).trans_eq (Finset.sum_sigma _ _ _)

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem combinedForest_weight_le (F : Finset (Sym2 V)) (s K : ℕ)
    (f : Finset V×List ℕ×List (List V)×(V→Bool)→ℝ) (h : ∀ a,0≤f a) :
    (∑ a∈combinedForestRoster F s K,f a)≤
      ∑ i∈Finset.range (s+1),∑ L∈Finset.range (K+1),
        ∑ S∈(Finset.univ : Finset V).powersetCard i,∑ ks∈lengthCompositions (2*s) L,
          ∑ ps∈forestAttachmentRoster (frozenNeighborhood F) ks S,
            ∑ c∈forestColourRoster (frozenNeighborhood F) S ps,f (S,ks,ps,c) := by
  classical
  let N := frozenNeighborhood F
  let B := (Finset.univ.powerset.filter (fun S : Finset V=>S.card≤s))
  let g (S : Finset V) := ∑ L∈Finset.range (K+1),∑ ks∈lengthCompositions (2*s) L,
    ∑ ps∈forestAttachmentRoster N ks S, ∑ c∈forestColourRoster N S ps,f (S,ks,ps,c)
  have hB : B = (Finset.range (s+1)).biUnion (fun i=>(Finset.univ:Finset V).powersetCard i) := by
    ext S
    simp only [B,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and,
      Finset.mem_biUnion,Finset.mem_range,Finset.mem_powersetCard]
    constructor
    · intro h
      exact ⟨S.card,by omega,rfl⟩
    · rintro ⟨i,hi,hS⟩
      omega
  unfold combinedForestRoster
  calc
    _ ≤ ∑ S∈B,g S := by
      apply (finite_biUnion_weight_le _ _ f h).trans
      apply Finset.sum_le_sum
      intro S _
      apply (finite_biUnion_weight_le _ _ f h).trans
      apply Finset.sum_le_sum
      intro L _
      apply (finite_biUnion_weight_le _ _ f h).trans
      apply Finset.sum_le_sum
      intro ks _
      apply (finite_biUnion_weight_le _ _ f h).trans
      apply Finset.sum_le_sum
      intro ps _
      exact finset_sum_image_le_of_nonneg _ _ f h
    _ ≤ ∑ i∈Finset.range (s+1),∑ S∈(Finset.univ:Finset V).powersetCard i,g S := by
      rw [hB]
      exact finite_biUnion_weight_le _ _ g (by
        intro S; apply Finset.sum_nonneg; intro L _; apply Finset.sum_nonneg; intro ks _
        apply Finset.sum_nonneg; intro ps _; exact Finset.sum_nonneg (fun c _=>h (S,ks,ps,c)))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      unfold g
      rw [Finset.sum_comm]

end JSP960.BookPrivateCavity.SameM
