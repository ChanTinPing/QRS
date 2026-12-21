module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCyclePrefixSignedGradientActual
public import BookJointSurvivalAllPairPool
@[expose] public section

/-! A large triple neighbourhood selects an actual positive K_{3,k}
template whose labelled parts have disjoint ranges. There is no
declared/hypothetical closing edge in this witness. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.AllPairPool
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def tripleNeighbourFinset {n : ℕ} (G : Graph) (r : Fin 3↪Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x=>∀ j,edge (r j).val x.val∈G)

def tripleBookEdges {n k : ℕ} (u : (Fin 3 ⊕ Fin k)↪Fin n) : Finset Edge :=
  Finset.univ.image (fun ij : Fin 3×Fin k=>
    edge (u (Sum.inl ij.1)).val (u (Sum.inr ij.2)).val)

theorem triple_book_edges_card {n k : ℕ} (u : (Fin 3⊕Fin k)↪Fin n) :
    (tripleBookEdges u).card=3*k := by
  unfold tripleBookEdges
  rw [Finset.card_image_of_injective]
  · simp
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    rcases edge_eq_iff.mp h with hp|hp
    · exact Prod.ext
        (Sum.inl.inj (u.injective (Fin.ext hp.1)))
        (Sum.inr.inj (u.injective (Fin.ext hp.2)))
    · cases u.injective (Fin.ext hp.1)

theorem large_triple_neighbour_selects_book {n k : ℕ}
    (G : Graph) (hG : Canonical G) (r : Fin 3↪Fin n)
    (hCard : k≤(tripleNeighbourFinset G r).card) :
    ∃ u : (Fin 3⊕Fin k)↪Fin n,tripleBookEdges u⊆G.toFinset := by
  classical
  obtain ⟨S,hS,hCardS⟩ := Finset.exists_subset_card_eq hCard
  let e : Fin k≃S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hCardS)).symm
  let v (a : Fin 3⊕Fin k) : Fin n := Sum.elim r (fun j=>(e j).val) a
  have hAdj (j : Fin k) (i : Fin 3) : edge (r i).val (e j).val.val∈G :=
    (Finset.mem_filter.mp (hS (e j).property)).2 i
  have hR (i : Fin 3) (j : Fin k) : r i≠(e j).val := by
    intro h
    have hp := hG _ (hAdj j i)
    rw [←h,edge_of_le (le_refl (r i).val)] at hp
    exact (lt_irrefl _ hp)
  have hIn : Function.Injective v := by
    intro a b hab
    rcases a with i|j <;> rcases b with i'|j'
    · exact congrArg Sum.inl (r.injective hab)
    · exact (hR i j' hab).elim
    · exact (hR i' j hab.symm).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext hab))
  refine ⟨⟨v,hIn⟩,?_⟩
  intro z hz
  obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hz
  exact List.mem_toFinset.mpr (hAdj ij.2 ij.1)

theorem triple_template_carrier_bound (n k : ℕ) :
    Fintype.card ((Fin 3⊕Fin k)↪Fin n)≤n^(3+k) := by
  have h := Fintype.card_le_of_injective
    (fun u : (Fin 3⊕Fin k)↪Fin n=>(u : (Fin 3⊕Fin k)→Fin n)) (by intro _ _ h; exact Function.Embedding.ext (fun x=>congrFun h x))
  simpa only [Fintype.card_fun,Fintype.card_sum,Fintype.card_fin] using h

theorem prefix_adjacent_host_edge_indicator {n : ℕ} (G : Graph) (hG : Canonical G)
    (u x : Fin n) :
    prefixAdjacency G u x=(if edge u.val x.val∈G then 1 else 0) := by
  have hE : (u≠x ∧ canonicalEdge u.val x.val∈G) ↔ edge u.val x.val∈G := by
    refine ⟨And.right,fun he=>⟨?_,he⟩⟩
    intro h
    have hs := hG _ he
    rw [h,edge_of_le (le_refl x.val)] at hs
    exact (lt_irrefl _ hs)
  simp only [prefixAdjacency,hE]

theorem triple_common_product_eq_card {n : ℕ} (G : Graph) (hG : Canonical G) (r : Fin 3↪Fin n) :
    let A := prefixAdjacency (N:=n) G
    (∑ x,A (r 0) x*A (r 1) x*A (r 2) x)=((tripleNeighbourFinset G r).card:ℝ) := by
  classical
  intro A
  have hPt (x : Fin n) : A (r 0) x*A (r 1) x*A (r 2) x=
      if ∀ j,edge (r j).val x.val∈G then 1 else 0 := by
    have hBit (j : Fin 3) : A (r j) x=(if edge (r j).val x.val∈G then 1 else 0) :=
      prefix_adjacent_host_edge_indicator G hG (r j) x
    rw [hBit 0,hBit 1,hBit 2]
    by_cases h0 : edge (r 0).val x.val∈G <;>
      by_cases h1 : edge (r 1).val x.val∈G <;>
      by_cases h2 : edge (r 2).val x.val∈G <;>
      simp [Fin.forall_fin_succ,h0,h1,h2]
  simp_rw [hPt]
  rw [←Finset.sum_filter]
  simp [tripleNeighbourFinset]

end
end JSP960.TrueFourCycle
