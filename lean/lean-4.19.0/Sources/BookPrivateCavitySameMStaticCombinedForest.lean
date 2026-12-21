module

public import BookPrivateCavitySameMStaticSusceptibilityCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators

theorem card_le_sum_cards_of_cover {K T : Type*} [DecidableEq T]
    (M : Finset T) (keys : Finset K) (f : K→Finset T)
    (h : ∀ x∈M,∃ k∈keys,x∈f k) :
    M.card≤∑ k∈keys,(f k).card := by
  classical
  exact (Finset.card_le_card (fun x hx=>Finset.mem_biUnion.mpr (h x hx))).trans Finset.card_biUnion_le

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def pairedMarks (S : Finset V) (s : ℕ) : Finset (Fin s→V×V) := by
  classical
  exact Finset.univ.filter (fun marks=>∀ i,(marks i).1∈S ∧ (marks i).2∈S)

theorem pairedMarks_card (S : Finset V) (s : ℕ) : (pairedMarks S s).card=S.card^(2*s) := by
  classical
  let e : {f // f∈pairedMarks S s} ≃ (Fin s→({x // x∈S}×{x // x∈S})) := {
    toFun := fun f i=> ⟨⟨(f.1 i).1,((Finset.mem_filter.mp f.2).2 i).1⟩,
      ⟨(f.1 i).2,((Finset.mem_filter.mp f.2).2 i).2⟩⟩
    invFun := fun f=> ⟨fun i=>((f i).1.1,(f i).2.1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>⟨(f i).1.2,(f i).2.2⟩⟩⟩
    left_inv := by intro f; apply Subtype.ext; funext i; rfl
    right_inv := by intro f; funext i; apply Prod.ext <;> apply Subtype.ext <;> rfl }
  have h := Fintype.card_congr e
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] at h
  rw [h,←pow_two,←pow_mul]

noncomputable def combinedForestRoster (F : Finset (Sym2 V)) (s K : ℕ) :
    Finset (Finset V×List ℕ×List (List V)×(V→Bool)) := by
  classical
  let N := frozenNeighborhood F
  exact (Finset.univ.powerset.filter (fun S : Finset V=>S.card≤s)).biUnion fun S=>
    (Finset.range (K+1)).biUnion fun L=>
      (lengthCompositions (2*s) L).biUnion fun ks=>
        (forestAttachmentRoster N ks S).biUnion fun ps=>
          (forestColourRoster N S ps).image fun c=>(S,ks,ps,c)

theorem mem_combinedForestRoster (F : Finset (Sym2 V)) (s K : ℕ)
    (S : Finset V) (ks : List ℕ) (ps : List (List V)) (c : V→Bool) :
    (S,ks,ps,c)∈combinedForestRoster F s K ↔
      S.card≤s ∧ ks.length=2*s ∧ ks.sum≤K ∧
      ps∈forestAttachmentRoster (frozenNeighborhood F) ks S ∧
      c∈forestColourRoster (frozenNeighborhood F) S ps := by
  classical
  simp only [combinedForestRoster,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_powerset,
    Finset.subset_univ,true_and,Finset.mem_range,Finset.mem_image,Prod.mk.injEq,
    mem_lengthCompositions]
  constructor
  · rintro ⟨S',hS,L,hL,ks',⟨hk,hs⟩,ps',hp,c',hc,rfl,rfl,rfl,rfl⟩
    exact ⟨hS,hk,by omega,hp,hc⟩
  · rintro ⟨hS,hk,hL,hp,hc⟩
    exact ⟨S,hS,ks.sum,by omega,ks,⟨hk,rfl⟩,ps,hp,c,hc,rfl,rfl,rfl,rfl⟩

end JSP960.BookPrivateCavity.SameM
