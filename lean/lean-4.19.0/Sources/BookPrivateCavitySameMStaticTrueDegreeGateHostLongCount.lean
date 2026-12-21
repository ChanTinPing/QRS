module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostLongCore
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeSector
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators
noncomputable section

def degreeGateNativeLongCover (N l r k : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  let A := physicalCompleteOffers N
  let T := liveProposals A G
  ((physicalCompleteGraph N).toFinset.filter fun e=>e∈G).biUnion fun e =>
    (univ : Finset (DegreeGateForkPlanCode k (l-k) (r-k))).biUnion
      fun D => degreeGateLongCoreInventory A T e l r k D

theorem degree_gate_native_sector_long_cover (N d l r k : ℕ) (G : Graph) :
    degreeGateNativeMarkedSector N d l r k G ⊆ degreeGateNativeLongCover N l r k G := by
  intro z hz
  let A := physicalCompleteOffers N
  let T := liveProposals A G
  obtain ⟨e,he,hz⟩ := mem_biUnion.mp hz
  obtain ⟨⟨m,n⟩,hM,rfl⟩ := mem_image.mp hz
  obtain ⟨hR,_,hType,hl,hr,hCut⟩ := mem_filter.mp hM
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hR
  have hE := physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)
  have he' : degreeGateOrderedState e=e :=
    Prod.ext (min_eq_left hE.1.le) (max_eq_right hE.1.le)
  have hkM : k≤m.1.length := by
    by_cases h : k≤m.1.length
    · exact h
    · exact False.elim ((Nat.lt_irrefl _) ((hCut _).mpr (Nat.lt_of_not_ge h)).choose)
  have hkN : k≤n.1.length := by
    by_cases h : k≤n.1.length
    · exact h
    · exact False.elim ((Nat.lt_irrefl _) ((hCut _).mpr (Nat.lt_of_not_ge h)).choose_spec.choose)
  have hM' := (degree_gate_direct_roster_spec T d e none m.1 m.2).mp hm
  have hN' := (degree_gate_direct_roster_spec T d e none n.1 n.2).mp hn
  have hV : degreeGateAllowedWord T (degreeGateOrderedState e) none m.1 := he'.symm ▸ hM'.1
  have hW : degreeGateAllowedWord T (degreeGateOrderedState e) none n.1 := he'.symm ▸ hN'.1
  have ht : m.2∈T := hM'.2.2.1
  have hT : degreeGateWordEnd (degreeGateOrderedState e) m.1∈m.2.edges := he'.symm ▸ hM'.2.2.2.2
  have hCover := degree_gate_long_core_inventory_mem A T (filter_subset _ _) e m.1 n.1 k
    hkM hkN (fun j hj=>(hCut j).mpr hj) hV hW m.2 ht hT
  change m.1.length=l at hl
  change n.1.length=r at hr
  subst l r
  exact mem_biUnion.mpr ⟨e,he,mem_biUnion.mpr ⟨_,mem_univ _,hCover⟩⟩

theorem degree_gate_physical_root_edges_card (N : ℕ) (G : Graph) :
    ((physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)).card≤N^2 := by
  have H : (physicalCompleteGraph N).toFinset ⊆ (range N).product (range N) := by
    intro e he
    have h := physicalCompleteGraph_labels N (List.mem_toFinset.mp he)
    exact Finset.mem_product.mpr ⟨mem_range.mpr (h.1.trans h.2),mem_range.mpr h.2⟩
  exact (card_filter_le _ _).trans ((card_le_card H).trans_eq (by simp [pow_two]))

theorem degree_gate_native_sector_crude_count (N d l r k L : ℕ) (G : Graph) (hk : k≤l)
    (hRow : ∀ x y,((liveProposals (physicalCompleteOffers N) G).filter
      fun t=>canonicalEdge x y∈t.edges).card≤L) :
    (degreeGateNativeMarkedSector N d l r k G).card ≤ N^2*2^(l+(r-k)+1)*L^(l+(r-k)+1) := by
  let X := (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)
  let Y := (univ : Finset (DegreeGateForkPlanCode k (l-k) (r-k)))
  let A := physicalCompleteOffers N
  let T := liveProposals A G
  let I := fun e D => degreeGateLongCoreInventory A T e l r k D
  let u := l+(r-k)
  have hY : Y.card=2^(u+1) := by
    change Fintype.card (DegreeGateForkPlanCode k (l-k) (r-k))=_
    rw [degree_gate_fork_plan_code_count,Nat.add_sub_of_le hk,pow_succ]
  refine (card_le_card (degree_gate_native_sector_long_cover N d l r k G)).trans ?_
  change (X.biUnion fun e=>Y.biUnion (I e)).card ≤ _
  calc
    _ ≤ ∑ _e∈X, Y.card*L^(u+1) := by
      refine (card_biUnion_le (s:=X) (t:=fun e=>Y.biUnion (I e))).trans ?_
      apply sum_le_sum
      intro e _
      refine (card_biUnion_le (s:=Y) (t:=I e)).trans ?_
      rw [←Nat.nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun D _=>degree_gate_long_core_inventory_card A T e l r k L D hRow)
    _ = X.card*Y.card*L^(u+1) := by simp [mul_assoc]
    _ ≤ _ := by
      rw [hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (degree_gate_physical_root_edges_card N G))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
