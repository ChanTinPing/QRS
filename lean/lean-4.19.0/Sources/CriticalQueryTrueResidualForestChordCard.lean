module

public import CriticalQueryTrueResidualForestCleanChordLaw
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem forest_pos_loopless (t : ForestShape) (x : ForestPosition t) : ¬forestPosAdj t x x := by
  induction t with
  | nil => exact nomatch x
  | cons c s hc hs =>
    rcases x with x|(x|x)
    · exact not_false
    · exact hc x
    · exact hs x

def forestShapeGraph (t : ForestShape) : SimpleGraph (ForestPosition t) where
  Adj := forestPosAdj t
  symm := ⟨fun x y => (forest_position_adj_symm t x y).mp⟩
  loopless := ⟨forest_pos_loopless t⟩

local instance (P : Prop) : Decidable P := Classical.propDecidable P

private def forestInd (p : Prop) : ℕ := if p then 1 else 0
private theorem forestInd_true : forestInd True = 1 := ite_eq_left trivial
private theorem forestInd_false : forestInd False = 0 := ite_eq_right id

private theorem forest_root_ind_card (t : ForestShape) :
    (∑ x : ForestPosition t, forestInd (forestPosRoot t x))=t.width := by
  induction t with
  | nil => rfl
  | cons c s hc hs =>
    change (∑ x : Unit ⊕ (ForestPosition c ⊕ ForestPosition s),
      forestInd (forestPosRoot (.cons c s) x))=_
    simp only [Fintype.sum_sum_type,Fintype.sum_unique,forestPosRoot,forestInd_true,forestInd_false,sum_const_zero,zero_add,ForestShape.width,hs,Nat.add_comm]

theorem forest_root_pos_card (t : ForestShape) :
    (∑ x : ForestPosition t, if forestPosRoot t x then (1:ℕ) else 0)=t.width :=
  forest_root_ind_card t

theorem forest_adj_pos_card (t : ForestShape) :
    (∑ x : ForestPosition t,∑ y : ForestPosition t,if forestPosAdj t x y then (1:ℕ) else 0)=
      2*t.edges := by
  change (∑ x : ForestPosition t,∑ y : ForestPosition t,forestInd (forestPosAdj t x y))=_
  induction t with
  | nil => rfl
  | cons c s hc hs =>
    change (∑ x : Unit ⊕ (ForestPosition c ⊕ ForestPosition s),
      ∑ y : Unit ⊕ (ForestPosition c ⊕ ForestPosition s),
        forestInd (forestPosAdj (.cons c s) x y))=_
    simp only [Fintype.sum_sum_type,forestPosAdj,forestInd_false,sum_const_zero,
      Fintype.sum_unique,zero_add,add_zero,forest_root_ind_card,sum_add_distrib,hc,hs,ForestShape.edges_cons]
    have hh : c.width+c.edges=c.mass := by unfold ForestShape.edges; have h:=c.width_le_mass; omega
    omega

theorem forest_shape_edge_card (t : ForestShape) : (forestShapeGraph t).edgeFinset.card=t.edges := by
  classical
  let G := forestShapeGraph t
  have he : (∑ x : ForestPosition t,G.degree x)=
      (∑ x : ForestPosition t,∑ y : ForestPosition t,if forestPosAdj t x y then (1:ℕ) else 0) := by
    apply sum_congr rfl
    intro x hx
    rw [←sum_filter]
    change (G.neighborFinset x).card = ∑ y ∈ univ.filter (fun y=>forestPosAdj t x y),1
    simp only [sum_const,nsmul_eq_mul,mul_one]
    congr 1
    ext y
    rw [SimpleGraph.mem_neighborFinset,mem_filter]
    simp only [mem_univ,true_and]
    rfl
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [he,forest_adj_pos_card] at hs
  change 2*t.edges = 2*(forestShapeGraph t).edgeFinset.card at hs
  omega

theorem forest_chord_pairs_card (t : ForestShape) :
    (forestChordPairs t).card=t.mass.choose 2-t.edges := by
  classical
  let G := forestShapeGraph t
  let H := (⊤ : SimpleGraph (ForestPosition t)).edgeFinset
  let f := Fintype.equivFin (ForestPosition t)
  have ce : (forestChordPairs t).card=(H \ G.edgeFinset).card := by
    apply card_bij (fun x _=>Sym2.mk x.1 x.2)
    · intro x hx
      have h : f x.1 < f x.2 ∧ ¬forestPosAdj t x.1 x.2 := (mem_filter.mp hx).2
      rw [mem_sdiff,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeFinset]
      exact ⟨fun he=> (ne_of_lt h.1) (congrArg f he),h.2⟩
    · intro x hx y hy hxy
      have xh : f x.1 < f x.2 := ((mem_filter.mp hx).2 : f x.1 < f x.2 ∧ _).1
      have yh : f y.1 < f y.2 := ((mem_filter.mp hy).2 : f y.1 < f y.2 ∧ _).1
      rcases Sym2.mk_eq_mk_iff.mp hxy with h|h
      · exact h
      · rw [h] at xh
        exact False.elim ((not_lt_of_ge (le_of_lt yh)) xh)
    · intro z hz
      induction z using Sym2.ind with
      | mk x y =>
        rw [mem_sdiff,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeFinset] at hz
        rcases lt_or_gt_of_ne (fun h=>hz.1 (f.injective h)) with h|h
        · exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h,hz.2⟩,rfl⟩
        · exact ⟨(y,x),mem_filter.mpr ⟨mem_univ _,h,
            fun e=>hz.2 ((forest_position_adj_symm t y x).mp e)⟩,Sym2.eq_swap⟩
  have sub : G.edgeFinset ⊆ H := by
    intro z hz
    induction z using Sym2.ind with
    | mk x y =>
      rw [SimpleGraph.mem_edgeFinset] at hz ⊢
      intro h
      change x=y at h
      subst y
      exact forest_pos_loopless t x hz
  rw [ce,card_sdiff_of_subset sub]
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,forest_position_card,forest_shape_edge_card]

end
end JSP960.CriticalQuery.FixedSample
