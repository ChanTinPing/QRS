module

public import TrueFourCycleIndependentOffShortRerootActualPair
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section

/-- Sharing is tested at the same raw candidate occurrence
after transporting by the grafted earlier word. -/
theorem off_short_shared_after_graft (P W V : DegreeGateWord) (i : ℕ) :
    DegreeGateSharedIndex (P++W) (P++V) (P.length+i) ↔
      DegreeGateSharedIndex W V i := by
  have hAncestor (Q : DegreeGateWord) (j : ℕ) (hJ : P.length+j<(P++Q).length)
      (hj : j<Q.length) :
      degreeGateAncestorAt (P++Q) ⟨P.length+j,hJ⟩ =
      (P++Q.take j,Q[j].1) := by
    unfold degreeGateAncestorAt
    congr 1
    · simp [List.take_append]
    · simp [List.getElem_append_right]
  constructor
  · rintro ⟨hW,hV,hEq⟩
    have hw : i<W.length := by simp only [List.length_append] at hW; omega
    have hv : i<V.length := by simp only [List.length_append] at hV; omega
    rw [hAncestor W i hW hw,hAncestor V i hV hv] at hEq
    refine ⟨hw,hv,?_⟩
    change (W.take i, W[i].1) = (V.take i, V[i].1)
    have hTip := congrArg Prod.snd hEq
    exact Prod.ext (List.append_cancel_left (congrArg Prod.fst hEq)) hTip
  · rintro ⟨hw,hv,hEq⟩
    have hW : P.length+i<(P++W).length := by simp [hw]
    have hV : P.length+i<(P++V).length := by simp [hv]
    refine ⟨hW,hV,?_⟩
    rw [hAncestor W i hW hw,hAncestor V i hV hv]
    change (W.take i, W[i].1) = (V.take i, V[i].1) at hEq
    have hTip := congrArg Prod.snd hEq
    exact Prod.ext (congrArg (P++·) (congrArg Prod.fst hEq)) hTip

/-- A local fork's next marked candidate is different exactly where
the original common positive ancestry ends. The last shared face
itself may lead to different outgoing children. -/
theorem off_short_true_cut_local (D : OffShortRawParts) :
    (¬DegreeGateSharedIndex D.leftWord D.rightWord (D.earlier.length+1)) ↔
    ¬DegreeGateSharedIndex ((D.terminal,D.leftStart)::D.left)
      ((D.terminal,D.rightStart)::D.right) 1 := by
  unfold OffShortRawParts.leftWord OffShortRawParts.rightWord
  simp only [List.append_assoc,List.singleton_append,off_short_shared_after_graft]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
