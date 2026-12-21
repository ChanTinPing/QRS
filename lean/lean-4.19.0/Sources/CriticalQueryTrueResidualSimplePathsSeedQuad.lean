module

public import CriticalQueryTrueResidualSimplePathsExtraDiagonals
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Positions along the seed, starting with the right-hand anchor. -/
def residualSeedQuad (x z : V) (q : V×V) : Fin 4→V :=
  ![z,q.1,q.2,x]

omit [Fintype V] [DecidableEq V] in
theorem residual_seedQuad_triangleFree (G : SimpleGraph V) (x z : V) (q : V×V)
    (hA : ¬G.Adj x q.1) (hB : ¬G.Adj z q.2) :
    ∀ a b c : Fin 4, G.Adj (residualSeedQuad x z q a) (residualSeedQuad x z q b) →
      G.Adj (residualSeedQuad x z q a) (residualSeedQuad x z q c) →
      ¬G.Adj (residualSeedQuad x z q b) (residualSeedQuad x z q c) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [residualSeedQuad,G.loopless,G.adj_comm]
 
theorem residual_seedQuad_injective (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (hxz : x≠z) (q : V×V) (hq : q∈residualSimpleThreeSeedRoster G x z) :
    Function.Injective (residualSeedQuad x z q) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := residual_simple_seed_four_distinct G x z hxz q hq
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [residualSeedQuad,eq_comm]

omit [Fintype V] [DecidableEq V] in
/-- With both free labels fresh, no old three-vertex face can use
a queried seed resource. The optional anchor chord is not queried. -/
theorem residual_seed_old_face_not_root (x z : V) (q : V×V)
    (H F : Finset V) (hFH : F⊆H) (h₁ : q.1∉H) (h₂ : q.2∉H)
    (a b : V) (ha : a∈F) (hb : b∈F) :
    ¬residualSimpleSeedEdgeHit x z s(a,b) q := by
  rintro (he|he|he)
  · rcases Sym2.eq_iff.mp he with ⟨_,he⟩|⟨_,he⟩
    · exact h₁ (he.symm ▸ hFH hb)
    · exact h₁ (he.symm ▸ hFH ha)
  · rcases Sym2.eq_iff.mp he with ⟨he,_⟩|⟨he,_⟩
    · exact h₁ (he.symm ▸ hFH ha)
    · exact h₁ (he.symm ▸ hFH hb)
  · rcases Sym2.eq_iff.mp he with ⟨he,_⟩|⟨he,_⟩
    · exact h₂ (he.symm ▸ hFH ha)
    · exact h₂ (he.symm ▸ hFH hb)

end
end JSP960.CriticalQuery.FixedSample

