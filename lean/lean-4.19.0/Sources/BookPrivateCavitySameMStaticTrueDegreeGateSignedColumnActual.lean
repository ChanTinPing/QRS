module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedColumn
public import BookPrivateCavitySameMStaticTrueDegreeGateTripleNeighbors
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_triple_labelset_of_no_large (N r : ℕ) (G : Graph)
    (hG : ∀ e∈G,e.1<e.2) (hN : ¬degreeGateTripleLarge N r G)
    (x y w : ℕ) (hx : x<N) (hy : y<N) (hw : w<N) (hxy : x≠y) (hxw : x≠w) (hyw : y≠w) :
    (degreeGateTripleLabelSet N G x y w).card < r := by
  classical
  let U (j : Fin 3) : Fin N := if j.val=0 then ⟨x,hx⟩ else if j.val=1 then ⟨y,hy⟩ else ⟨w,hw⟩
  have hU (u : Fin 3) : (U u).val=x ∨ (U u).val=y ∨ (U u).val=w := by
    fin_cases u <;> simp [U]
  have hInj : Function.Injective U := by
    intro u v h
    have hz := congrArg Fin.val h
    fin_cases u <;> fin_cases v <;> first | rfl | (norm_num [U] at hz; exact False.elim (by tauto))
  have hE : degreeGateTripleLabelSet N G x y w = (degreeGateCommonTriple N G U).map Fin.valEmbedding := by
    ext z
    simp only [degreeGateTripleLabelSet,mem_filter,mem_range,mem_map,Fin.valEmbedding_apply]
    constructor
    · rintro ⟨hz,h₁,h₂,h₃⟩
      refine ⟨⟨z,hz⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      intro j
      rcases hU j with h|h|h <;> simpa [h] using (show canonicalEdge (U j).val z∈G from
        by rw [h]; first | exact h₁ | exact h₂ | exact h₃)
    · rintro ⟨i,hi,rfl⟩
      refine ⟨i.isLt,?_⟩
      have h := (mem_filter.mp hi).2
      exact ⟨h 0,h 1,h 2⟩
  rw [hE,card_map]
  apply Nat.lt_of_not_ge
  intro hr
  exact hN ((degree_gate_large_triple_iff_codegree N r G hG).mpr ⟨U,hInj,hr⟩)

theorem degree_gate_walk2_l2_actual_no_large (N r : ℕ) (G : Graph) (A : Finset Offer)
    (hA : ∀ t∈A,Eligible G t) (hG : ∀ e∈G,e.1<e.2 ∧ e.2<N)
    (hT : ¬degreeGateTripleLarge N r G)
    (H : ℝ) (hH : 0≤H) (hRow : ∀ g∈G,degreeGateIncDegree A g≤H)
    (e : Edge) (he : e∈G) :
    (∑ f∈G.toFinset,(degreeGateWalk2 G.toFinset A e f)^2) ≤ 4*H^2*(1+(r+4:ℕ)) := by
  apply degree_gate_walk2_column_l2_sq N r G A hA hG _ H hH hRow e he
  intro x y w hx hy hw hxy hxw hyw
  exact (degree_gate_triple_labelset_of_no_large N r G (fun e he => (hG e he).1)
    hT x y w hx hy hw hxy hxw hyw).le

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
