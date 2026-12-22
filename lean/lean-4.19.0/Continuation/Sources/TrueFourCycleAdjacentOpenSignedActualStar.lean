module

-- Source only. Literal physical star labels for the fully grouped
-- signed kernel, and the actual n * degree endpoint census.
public import TrueFourCycleAdjacentOpenSignedStarPullback
public import TrueFourCycleAdjacentOpenLocalBoxSupport
public import TrueFourCycleEffectivePhysicalStarMatrix
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

theorem adjacent_local_neighbor_mem {n : ℕ} (g : Graph) (v x : Fin n) :
    x∈adjacentLocalLiveNbr g v ↔ v≠x ∧ edge v.val x.val∈g.toFinset := by
  simp only [adjacentLocalLiveNbr,Finset.mem_filter,Finset.mem_univ,true_and]

theorem adjacent_live_anchor_exists {n : ℕ} {g : Graph} {v x : Fin n}
    (hx : x∈adjacentLocalLiveNbr g v) : v.val∈graphEndpoints g := by
  have he := (adjacent_local_neighbor_mem g v x).mp hx |>.2
  change v.val∈(g.toFinset.image Prod.fst) ∪ (g.toFinset.image Prod.snd)
  rcases spoke_endpoint v.val x.val with h|h
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,he,h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,he,h⟩)

/-- A real current neighbour and a physical spoke edge are the same
coordinate. The endpoints and the sorted physical edge, not a separate
order on the star, determine the equivalence. -/
def adjacentOpenPhysicalNeighborEquiv {n : ℕ} (g : Graph) (v : Fin n)
    (hv : v.val∈graphEndpoints g) (hG : ∀ e∈g.toFinset,e.1<e.2)
    (hN : ∀ e∈g.toFinset,e.2<n) :
    adjacentLocalLiveNbr g v ≃ effectivePhysicalSpoke g ⟨v.val,hv⟩ where
  toFun := fun x=>⟨⟨edge v.val x.val.val,(adjacent_local_neighbor_mem g v x.val).mp x.property |>.2⟩,
    spoke_endpoint v.val x.val.val⟩
  invFun := fun e=>by
    let a := offEndpoint v.val e.val.val
    have he := star_edge_offEndpoint v.val e.val.val (hG e.val.val e.val.property) e.property
    have ha : a<n := by
      have h := hN e.val.val e.val.property
      have hs := hG e.val.val e.val.property
      unfold a offEndpoint
      split <;> omega
    refine ⟨⟨a,ha⟩,(adjacent_local_neighbor_mem g v ⟨a,ha⟩).mpr ⟨?_,?_⟩⟩
    · intro h
      exact he.2 ((congrArg Fin.val h).symm)
    · change edge v.val a∈g.toFinset
      rw [he.1]
      exact e.val.property
  left_inv := by
    intro a
    apply Subtype.ext
    apply Fin.ext
    change offEndpoint v.val (edge v.val a.val.val)=a.val.val
    exact offEndpoint_of_spoke _ _ (fun h=>
      ((adjacent_local_neighbor_mem g v a.val).mp a.property).1 (Fin.ext h))
  right_inv := by
    intro e
    apply Subtype.ext
    apply Subtype.ext
    exact (star_edge_offEndpoint v.val e.val.val (hG e.val.val e.val.property) e.property).1

def adjacentOpenActualSignedStars {n : ℕ} (g : Graph)
    (hG : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (M : (u : GraphVertex g)→Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ) :
    AdjacentWedgeKey n→ℝ :=
  adjacentOpenSignedStarPullback (adjacentLocalLiveNbr g)
    (fun v a c=>if hv : v.val∈graphEndpoints g then
      M ⟨v.val,hv⟩ (adjacentOpenPhysicalNeighborEquiv g v hv hG hN a)
        (adjacentOpenPhysicalNeighborEquiv g v hv hG hN c) else 0)
    (fun a c=>edge a.val c.val∉g.toFinset)

theorem adjacent_open_actual_signed_stars_mass {n : ℕ} (g : Graph)
    (hG : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (M : (u : GraphVertex g)→Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    {D B : ℝ} (hD : 0≤D) (hB : 0≤B)
    (hDeg : ∀ v : Fin n,((adjacentLocalLiveNbr g v).card:ℝ)≤D)
    (hM : ∀ u : GraphVertex g,
      (∑ i,∑ j,|M u i j|)≤(Fintype.card (effectivePhysicalSpoke g u):ℝ)*B) :
    (∑ w : AdjacentWedgeKey n,|adjacentOpenActualSignedStars g hG hN M w|)≤(n:ℝ)*D*B := by
  let H := adjacentLocalLiveNbr (n:=n) g
  let A (v : Fin n) (a c : H v) : ℝ :=
    if hv : v.val∈graphEndpoints g then M ⟨v.val,hv⟩
      (adjacentOpenPhysicalNeighborEquiv g v hv hG hN a)
      (adjacentOpenPhysicalNeighborEquiv g v hv hG hN c) else 0
  refine (adjacent_open_signed_star_pullback_total H A (fun a c=>edge a.val c.val∉g.toFinset)).trans ?_
  have hP (v : Fin n) : (∑ a : H v,∑ c : H v,|A v a c|)≤D*B := by
    by_cases hv : v.val∈graphEndpoints g
    · let u : GraphVertex g := ⟨v.val,hv⟩
      let e := adjacentOpenPhysicalNeighborEquiv g v hv hG hN
      have hE : (Fintype.card (effectivePhysicalSpoke g u):ℝ)=((H v).card:ℝ) := by
        exact_mod_cast ((Fintype.card_congr e).symm.trans (Fintype.card_coe (H v)))
      have hSum : (∑ a : H v,∑ c : H v,|A v a c|) =
          ∑ a : effectivePhysicalSpoke g u,∑ c : effectivePhysicalSpoke g u,|M u a c| := by
        calc
          _ = ∑ a : H v,∑ c : H v,|M u (e a) (e c)| := by simp only [A,dite_eq_left hv,u,e]
          _ = ∑ a : H v,∑ c : effectivePhysicalSpoke g u,|M u (e a) c| :=
            Finset.sum_congr rfl (fun a _=>Equiv.sum_comp e (fun c=>|M u (e a) c|))
          _ = _ := Equiv.sum_comp e (fun a=>∑ c : effectivePhysicalSpoke g u,|M u a c|)
      rw [hSum]
      exact (hM u).trans (by rw [hE]; exact mul_le_mul_of_nonneg_right (hDeg v) hB)
    · simpa only [A,dite_eq_right hv,abs_zero,Finset.sum_const_zero] using mul_nonneg hD hB
  exact (Finset.sum_le_sum (fun v _=>hP v)).trans_eq
    (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring)

#print axioms adjacent_open_actual_signed_stars_mass
end
end JSP960.TrueFourCycle
