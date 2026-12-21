module

public import SATEnergyFactoryReservoir
@[expose] public section

/-!
# Both physical reservoirs lose at most the original hole stock

The open formula stores left gaps only, but an injection of all used
left ports has exactly as many distinct occupied right ports. The true
right-side stock estimate requires no independent model of those holes.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite
namespace Response.SATModel.EnergyBridge

variable {I A : Type} [Fintype I] {h : ℕ}

def actualRightUsed (G : OpenGraph I h) : Finset I :=
  (Finset.univ : Finset (Used G.1)).map G.2

theorem right_hole_iff_missing (l r : I → A) (P : Pairing flip (col l r))
    (G : OpenGraph I h) (hshow : exhibit G = Bipartite.visible l r P) (x : I) :
    P.Hole (Sum.inr x) ↔ x∉actualRightUsed G := by
  constructor
  · intro ho hx
    obtain ⟨z,_,hz⟩ := Finset.mem_map.mp hx
    have he : (Sum.inl z.val,Sum.inr x) ∈ exhibit G := ⟨z,by simp only [hz]⟩
    rw [hshow] at he
    exact ho _ (P.symm he.1)
  · intro hn y hy
    cases y with
    | inl y =>
      have he : (Sum.inl y,Sum.inr x)∈Bipartite.visible l r P := ⟨P.symm hy,rfl⟩
      rw [← hshow] at he
      obtain ⟨a,ha⟩ := he
      have hx : G.2 a=x := Sum.inr.inj (congrArg Prod.snd ha)
      exact hn (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,hx⟩)
    | inr y =>
      have hside := congrArg Prod.fst (P.typed hy)
      change true=false at hside
      contradiction

theorem actualRightGaps_card (G : OpenGraph I h) :
    (actualRightUsed G)ᶜ.card=h := by
  unfold actualRightUsed
  rw [Finset.card_compl,Finset.card_map,Finset.card_univ,Response.SATGraph.used_card]
  exact Nat.sub_sub_self (by simpa [← G.1.property] using Finset.card_le_univ G.1.val)

theorem right_stock_le_open_holes (l r : I → A)
    (P : Pairing flip (col l r)) (G : OpenGraph I h)
    (hshow : exhibit G = Bipartite.visible l r P) (a : A) :
    P.stock (true,a)≤h := by
  let e : {x : I // r x=a ∧ x∉actualRightUsed G} → P.Supply (true,a) := fun x =>
    ⟨Sum.inr x.val,Prod.ext rfl x.property.1,(right_hole_iff_missing l r P G hshow x.val).mpr x.property.2⟩
  have hi : Function.Injective e := fun _ _ he => Subtype.ext (Sum.inr.inj (congrArg Subtype.val he))
  have hs : Function.Surjective e := by
    rintro ⟨z,hc,hh⟩
    cases z with
    | inl x =>
      have he := congrArg Prod.fst hc
      change false=true at he
      contradiction
    | inr x =>
      exact ⟨⟨x,congrArg Prod.snd hc,(right_hole_iff_missing l r P G hshow x).mp hh⟩,rfl⟩
  unfold Pairing.stock
  have he := Fintype.card_congr (Equiv.ofBijective e ⟨hi,hs⟩)
  refine (card_same_fintype _ _).le.trans (he.symm.le.trans ?_)
  rw [Fintype.card_subtype]
  refine (Finset.card_le_card (t:=(actualRightUsed G)ᶜ) (fun x hx => ?_)).trans_eq (actualRightGaps_card G)
  exact (Finset.mem_compl.2 (Finset.mem_filter.mp hx).2.2)

#print axioms right_stock_le_open_holes
end Response.SATModel.EnergyBridge
