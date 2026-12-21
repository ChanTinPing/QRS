module

public import BookPrivateCavitySameMStaticTrueDegreeGateWeightedSchedules
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateAncestorAt (W : DegreeGateWord) (i : Fin W.length) : DegreeGateWordOffer :=
  (W.take i.1,W[i.1].1)

theorem degree_gate_ancestor_at_length (W : DegreeGateWord) (i : Fin W.length) :
    (degreeGateAncestorAt W i).1.length=i.1 := by
  simp [degreeGateAncestorAt,Nat.min_eq_left i.2.le]

theorem degree_gate_ancestor_at_injective (W : DegreeGateWord) :
    Function.Injective (degreeGateAncestorAt W) := by
  intro i j h
  apply Fin.ext
  have he := congrArg (fun q : DegreeGateWordOffer=>q.1.length) h
  simpa only [degree_gate_ancestor_at_length] using he

theorem degree_gate_ancestor_at_all (W : DegreeGateWord) (q : DegreeGateWordOffer) :
    DegreeGateStrictCone q W ↔ ∃ i : Fin W.length,degreeGateAncestorAt W i=q := by
  constructor
  · intro h
    obtain ⟨r,V,hV⟩ := h
    obtain ⟨A,u⟩ := q
    subst W
    have hI : A.length < ((A++[(u,r)])++V).length := by simp
    refine ⟨⟨A.length,hI⟩,?_⟩
    unfold degreeGateAncestorAt
    congr 1
    · simp [List.append_assoc]
    · simp [List.append_assoc,List.getElem_append_right]
  · rintro ⟨i,rfl⟩
    refine ⟨W[i.1].2,W.drop (i.1+1),?_⟩
    change W.take i.1 ++ [(W[i.1].1,W[i.1].2)] ++ W.drop (i.1+1)=W
    rw [Prod.eta,List.append_assoc]
    change W.take i.1 ++ (W[i.1] :: W.drop (i.1+1)) = W
    rw [←List.drop_eq_getElem_cons i.2]
    exact List.take_append_drop _ _

theorem degree_gate_common_ancestor_indices (W V : DegreeGateWord)
    (i : Fin W.length) (j : Fin V.length)
    (h : degreeGateAncestorAt W i=degreeGateAncestorAt V j) :
    i.1=j.1 ∧ ∀ (a : Fin W.length) (b : Fin V.length),a.1 = b.1 → a < i →
      degreeGateAncestorAt W a=degreeGateAncestorAt V b := by
  have hEq := congrArg (fun q : DegreeGateWordOffer=>q.1.length) h
  have he : i.1=j.1 := by simpa only [degree_gate_ancestor_at_length] using hEq
  refine ⟨he,?_⟩
  intro a b hab ha
  have hAB : W.take i.1=V.take j.1 := congrArg Prod.fst h
  have hb : b.1 < j.1 := by
    have ha : a.1 < i.1 := ha
    omega
  apply Prod.ext
  · have hTake := congrArg (List.take a.1) hAB
    change W.take a.1=V.take b.1
    simpa [List.take_take,Nat.min_eq_left ha.le,←hab,←he] using hTake
  · have h1 : a.1 < (W.take i.1).length := by
      rw [List.length_take,Nat.lt_min]
      exact ⟨ha,a.2⟩
    have h2 : a.1 < (V.take j.1).length := by rwa [←hAB]
    have hX : (W.take i.1)[a.1] = (V.take j.1)[a.1] := by simp [hAB]
    have hY : W[a.1]=V[a.1]'(hab ▸ b.2) := by simpa only [List.getElem_take] using hX
    change W[a.1].1 = V[b.1].1
    exact congrArg Prod.fst (hY.trans (by congr))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
