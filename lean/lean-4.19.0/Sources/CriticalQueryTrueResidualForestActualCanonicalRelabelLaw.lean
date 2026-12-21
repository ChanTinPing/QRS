module

public import CriticalQueryTrueResidualForestActualCanonicalBad
public import CriticalQueryTrueResidualForestActualCanonicalRelabel
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Poissonization
open scoped Classical
noncomputable section
variable {V W : Type*} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]

def forestCanonicalStateEquiv (e : V ≃o W) : CanonicalForestState V ≃ CanonicalForestState W :=
  (forestOrderedEdgeEquiv e).finsetCongr.subtypeEquiv
    (fun S=>forest_relabel_isAcyclic _ _ (forestCanonicalGraphIso e S))

theorem forest_canonical_state_equiv_card (e : V ≃o W) (S : CanonicalForestState V) :
    (forestCanonicalStateEquiv e S).val.card=S.val.card := card_map _

def forestCanonicalLaw (V : Type*) [LinearOrder V] [Fintype V] (p : ℝ) (hp : 0<p) (hp1 : p<1) :
    FiniteLaw (CanonicalForestState V) :=
  edgeProductConditionedLaw (forestGraphicFeasible forestCanonicalLeft forestCanonicalRight)
    (forest_graphic_empty _ _) p hp hp1

theorem forest_canonical_law_equiv_mass (e : V ≃o W) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (S : CanonicalForestState V) :
    (forestCanonicalLaw W p hp hp1).mass (forestCanonicalStateEquiv e S) =
      (forestCanonicalLaw V p hp hp1).mass S := by
  let b := p/(1-p)
  let T := forestCanonicalStateEquiv e
  change b^(T S).val.card/(∑ s : CanonicalForestState W,b^s.val.card)=
    b^S.val.card/(∑ s : CanonicalForestState V,b^s.val.card)
  rw [forest_canonical_state_equiv_card]
  congr 1
  rw [←T.sum_comp (fun s=>b^s.val.card)]
  simp only [T,forest_canonical_state_equiv_card]

theorem forest_canonical_directed_equiv (e : V ≃o W) (S : CanonicalForestState V) :
    forestCanonicalDirected (forestCanonicalStateEquiv e S)=
      (forestCanonicalDirected S).map (e.toEquiv.prodCongr e.toEquiv).toEmbedding := by
  ext ⟨x,y⟩
  simp only [forestCanonicalDirected,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
  let I := forestCanonicalGraphIso e S.val
  have hxy : e (e.symm x)=x := e.apply_symm_apply x
  have hyy : e (e.symm y)=y := e.apply_symm_apply y
  constructor
  · intro h
    refine ⟨(e.symm x,e.symm y),?_,Prod.ext hxy hyy⟩
    apply I.map_rel_iff.mp
    change (forestGraphicGraph forestCanonicalLeft forestCanonicalRight
      (forestCanonicalStateEquiv e S).val).Adj (e (e.symm x)) (e (e.symm y))
    rwa [hxy,hyy]
  · rintro ⟨⟨u,v⟩,h,he⟩
    have h' : (forestGraphicGraph forestCanonicalLeft forestCanonicalRight
      (forestCanonicalStateEquiv e S).val).Adj (e u) (e v) := I.map_rel_iff.mpr h
    have h₁ : e u=x := congrArg Prod.fst he
    have h₂ : e v=y := congrArg Prod.snd he
    simpa only [h₁,h₂] using h'

#print axioms forest_canonical_law_equiv_mass
#print axioms forest_canonical_directed_equiv
end
end JSP960.CriticalQuery.Predictable
