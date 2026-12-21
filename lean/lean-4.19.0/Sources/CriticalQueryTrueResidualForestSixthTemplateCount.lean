module

public import CriticalQueryTrueResidualForestSixthTemplate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def sixTemplateCount (H : Finset X) (G : SimpleGraph X) (c : Fin 6→Fin 6) : ℕ :=
  Nat.card {g : SixPatternEmbed H c // sixTemplateOK G c g.val}

/-- Closed-walk pattern mass is exactly the ordinary injective positive
template count, not weighted by a trajectory or a multiplicity of quotient
representatives. The original cyclic slots are kept labelled. -/
theorem six_pattern_mass_eq_template_count (H : Finset X) (G : SimpleGraph X)
    (c : Fin 6→Fin 6) (hmin : ∀ i,c i ≤ i) (hid : ∀ i,c (c i)=c i) :
    sixPatternMass H (forestAdjMatrix G) c = (sixTemplateCount H G c:ℝ) := by
  classical
  let O := (sixWalkTuples H).filter (fun a=>sixCanon (sixWalkRoles a)=c)
  let F := O.filter (sixWalkOK G)
  let e := sixPatternEmbeddingEquiv H c hmin hid
  have he : {a // a∈F} ≃ {g : SixPatternEmbed H c // sixTemplateOK G c g.val} := {
    toFun := fun a=>by
      have hh := mem_filter.mp a.property
      let z : SixPatternAssign H c := ⟨a.val,mem_filter.mp hh.1⟩
      exact ⟨e z,(six_pattern_embedding_preserves_actual H G c hmin hid z).mp hh.2⟩
    invFun := fun g=>by
      let z := e.symm g.val
      have hi : sixTemplateOK G c (e z).val := by dsimp only [z]; rw [e.apply_symm_apply]; exact g.property
      exact ⟨z.val,mem_filter.mpr ⟨mem_filter.mpr z.property,
        (six_pattern_embedding_preserves_actual H G c hmin hid z).mpr hi⟩⟩
    left_inv := fun a=>by
      apply Subtype.ext
      let z : SixPatternAssign H c := ⟨a.val,mem_filter.mp (mem_filter.mp a.property).1⟩
      change (e.symm (e z)).val=a.val
      rw [e.symm_apply_apply]
    right_inv := fun g=>by
      apply Subtype.ext
      change e (e.symm g.val)=g.val
      exact e.apply_symm_apply g.val
  }
  have hcard : F.card=sixTemplateCount H G c := by
    have h := Nat.card_congr he
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
    exact h
  unfold sixPatternMass
  change (∑ a ∈ O,sixWalkWeight (forestAdjMatrix G) a)=_
  simp only [sixWalkWeight_adj,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hcard

theorem six_template_count_graph (H : Finset X) (G : SimpleGraph X)
    (c : Fin 6→Fin 6) (hL : ∀ i,c i≠c (i+1)) :
    sixTemplateCount H G c =
      Nat.card {g : SixPatternEmbed H c // ∀ x y,(sixPatternGraph c).Adj x y → G.Adj (g.val x) (g.val y)} := by
  apply Nat.card_congr
  exact {
    toFun := fun g=>⟨g.val,(six_pattern_edges_expected c hL G g.val).mp g.property⟩
    invFun := fun g=>⟨g.val,(six_pattern_edges_expected c hL G g.val).mpr g.property⟩
    left_inv := fun g=>Subtype.ext rfl
    right_inv := fun g=>Subtype.ext rfl
  }

end
end JSP960.CriticalQuery.FixedSample
