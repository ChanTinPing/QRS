module

public import TrueFourCycleLongInjectiveSeamWord
public import Mathlib.Data.List.TakeDrop
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem longInjective_append_single_end (x v : ℕ) (W : List ℕ) :
    longInjectiveArmEnd x (W++[v])=v := by
  induction W generalizing x with
  | nil => rfl
  | cons w W ih => exact ih w

theorem longInjective_link_bridge_reverse_iff (G : Graph) (x y : ℕ) (B : List ℕ) :
    longInjectiveLinkWalk G x (B.reverse++[y]) ↔
      longInjectiveLinkWalk G y B ∧ edge x (longInjectiveArmEnd y B)∈G := by
  refine ⟨?_,fun H=>longInjective_link_bridge_reverse G x y B H.1 H.2⟩
  induction B generalizing y with
  | nil => intro h; exact ⟨trivial,h.1⟩
  | cons w B ih =>
    rw [List.reverse_cons] 
    intro h
    obtain ⟨hBefore,hBack⟩ :=
      (longInjective_link_append_exact G x (B.reverse++[w]) [y]).mp h
    have hBack' : edge w y∈G := by
      simpa only [longInjective_append_single_end,longInjectiveLinkWalk,and_true] using hBack
    obtain ⟨hTail,hSeam⟩ := ih w hBefore
    exact ⟨⟨by simpa only [edge_comm y w] using hBack',hTail⟩,hSeam⟩

/-- No fullness assumption on the positive matrix paths: the exact
length split of an old-free simple endpoint word is itself a genuine
two-arm path in the original fork frame. -/
theorem longInjective_fixed_frame_from_seam_word {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (a b : ℕ) (W : List ℕ)
    (hLen : W.length=a+b) (hSorted : ∀ e∈G.toFinset,e.1<e.2)
    (hN : W.Nodup) (hOld : ∀ v∈W,v∉F.old)
    (hElig : ∀ v∈F.leftStart::(W++[F.rightStart]),
      v<N ∧ v≠F.anchor ∧ edge F.anchor v∈G)
    (hWalk : longInjectiveLinkWalk G F.leftStart (W++[F.rightStart])) :
    let P := (W.take a,(W.drop a).reverse)
    F.Paths a b P ∧ longInjectiveSeamVertices F.rightStart P=W++[F.rightStart] := by
  intro P
  have hA : P.1.length=a := by simp [P,hLen,Nat.le_add_right]
  have hB : P.2.length=b := by simp [P,hLen]
  have hJoin : P.1++P.2.reverse=W := by simp [P,List.take_append_drop]
  have hSafe : longInjectiveProtectedArms F.old P.1 P.2 := by
    obtain ⟨hL,hR,hDis⟩ := List.nodup_append.mp (hJoin.symm ▸ hN)
    refine ⟨hL,by simpa only [List.nodup_reverse] using hR,?_,?_,?_⟩
    · intro v hv
      exact hOld v (hJoin ▸ List.mem_append.mpr (Or.inl hv))
    · intro v hv
      exact hOld v (hJoin ▸ List.mem_append.mpr (Or.inr (List.mem_reverse.mpr hv)))
    · intro v hv hv'
      exact hDis hv (List.mem_reverse.mpr hv')
  have hFull : longInjectiveSeamVertices F.rightStart P = W++[F.rightStart] := by
    unfold longInjectiveSeamVertices
    rw [hJoin]
  have hWA : longInjectiveLinkWalk G F.leftStart P.1 ∧
    longInjectiveLinkWalk G (longInjectiveArmEnd F.leftStart P.1) (P.2.reverse++[F.rightStart]) := by
      apply (longInjective_link_append_exact G _ _ _).mp
      rw [←List.append_assoc,hJoin]
      exact hWalk
  obtain ⟨hWB,hClose⟩ := (longInjective_link_bridge_reverse_iff G _ _ _).mp hWA.2
  have hEnds : longInjectiveArmEnd F.leftStart P.1≠longInjectiveArmEnd F.rightStart P.2 := by
    intro hEq
    have hBad := hSorted _ (List.mem_toFinset.mpr hClose)
    rw [hEq] at hBad
    simp [edge] at hBad
  refine ⟨⟨hA,hB,hSafe,?_,?_,hWA.1,hWB,hEnds,hClose⟩,hFull⟩
  · intro v hv
    apply hElig
    rcases List.mem_cons.mp hv with h|h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl
        (hJoin ▸ List.mem_append.mpr (Or.inl h)))))
  · intro v hv
    apply hElig
    rcases List.mem_cons.mp hv with h|h
    · simp [h]
    · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl
        (hJoin ▸ List.mem_append.mpr (Or.inr (List.mem_reverse.mpr h))))))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
