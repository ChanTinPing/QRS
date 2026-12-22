module

public import BookPrivateCavitySameMStaticTrueDegreeGateTripleTemplate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateCommonTriple (N : ℕ) (G : Graph) (u : Fin 3→Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun x => ∀ i, canonicalEdge (u i).val x.val∈G

theorem degree_gate_large_triple_iff_codegree (N r : ℕ) (G : Graph)
    (hG : ∀ e∈G,e.1<e.2) :
    degreeGateTripleLarge N r G ↔
      ∃ u : Fin 3→Fin N, Function.Injective u ∧ r≤(degreeGateCommonTriple N G u).card := by
  constructor
  · rintro ⟨f,hf,hE⟩
    let u (i : Fin 3) := f ⟨i.val,by have := i.isLt; omega⟩
    let F (j : Fin r) := f ⟨j.val+3,by have := j.isLt; omega⟩
    have hi : Function.Injective F := by
      intro i j e
      apply Fin.ext
      have H := congrArg Fin.val (hf e)
      dsimp [F] at H
      omega
    refine ⟨u,fun _ _ h => Fin.ext (congrArg (fun z : Fin (r+3) => z.val) (hf h)),?_⟩
    have hS : Finset.univ.image F⊆degreeGateCommonTriple N G u := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,fun i => hE i j⟩
    simpa [card_image_of_injective _ hi] using card_le_card hS
  · rintro ⟨u,hu,hr⟩
    obtain ⟨A,hA,hCard⟩ := exists_subset_card_eq hr
    let eq : ↥A ≃ Fin r := Fintype.equivFinOfCardEq (by simpa using hCard)
    let F (j : Fin r) := (eq.symm j).val
    have hFin : Function.Injective F := fun i j h => eq.symm.injective (Subtype.ext h)
    have hEv (j : Fin r) (i : Fin 3) : canonicalEdge (u i).val (F j).val∈G :=
      (mem_filter.mp (hA (eq.symm j).2)).2 i
    have hNe (j : Fin r) (i : Fin 3) : u i ≠ F j := by
      intro h
      have H := hG _ (hEv j i)
      rw [h] at H
      simp [canonicalEdge] at H
    let f (z : Fin (r+3)) := if h : z.val<3 then u ⟨z.val,h⟩ else F ⟨z.val-3,by have := z.isLt; omega⟩
    refine ⟨f,?_ ,?_⟩
    · intro x y h
      by_cases hx : x.val<3 <;> by_cases hy : y.val<3
      · simp only [f,dite_eq_left hx,dite_eq_left hy] at h
        exact Fin.ext (congrArg (fun z : Fin 3 => z.val) (hu h))
      · simp only [f,dite_eq_left hx,dite_eq_right hy] at h
        exact (hNe _ _ h).elim
      · simp only [f,dite_eq_right hx,dite_eq_left hy] at h
        exact (hNe _ _ h.symm).elim
      · simp only [f,dite_eq_right hx,dite_eq_right hy] at h
        have H := congrArg Fin.val (hFin h)
        apply Fin.ext
        dsimp at H
        omega
    · intro a b
      have ha : a.val<3 := a.isLt
      have hb : ¬(b.val+3)<3 := by omega
      simpa [f,ha,hb] using hEv b a

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
