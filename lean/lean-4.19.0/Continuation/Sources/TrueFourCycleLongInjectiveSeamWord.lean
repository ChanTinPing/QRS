module

public import TrueFourCycleLongInjectiveNativeFrame
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem longInjective_link_append_exact (G : Graph) (x : ℕ) (A B : List ℕ) :
    longInjectiveLinkWalk G x (A++B) ↔
      longInjectiveLinkWalk G x A ∧ longInjectiveLinkWalk G (longInjectiveArmEnd x A) B := by
  induction A generalizing x with
  | nil => simp [longInjectiveLinkWalk,longInjectiveArmEnd]
  | cons y A ih =>
    simp only [List.cons_append,longInjectiveLinkWalk,longInjectiveArmEnd,ih,and_assoc]

theorem longInjective_link_bridge_reverse (G : Graph) (x y : ℕ) (B : List ℕ)
    (hB : longInjectiveLinkWalk G y B) (h : edge x (longInjectiveArmEnd y B)∈G) :
    longInjectiveLinkWalk G x (B.reverse++[y]) := by
  induction B generalizing y with
  | nil => exact ⟨h,trivial⟩
  | cons v B ih =>
    obtain ⟨hEdge,hTail⟩ := hB
    have hW := ih v hTail h
    rw [List.reverse_cons,List.append_assoc]
    change longInjectiveLinkWalk G x (B.reverse++v::[y])
    have hBack : edge v y∈G := by simpa only [edge_comm v y] using hEdge
    have hJoin : longInjectiveLinkWalk G x ((B.reverse++[v])++[y]) := by
      apply (longInjective_link_append_exact G x _ _).mpr
      refine ⟨hW,?_⟩
      have hEnd : longInjectiveArmEnd x (B.reverse++[v])=v := by
        suffices he : ∀ (w : List ℕ) (t : ℕ),longInjectiveArmEnd t (w++[v])=v from he _ _
        intro w
        induction w with
        | nil => exact fun _=>rfl
        | cons z L hL => exact fun _=>hL z
      rw [hEnd]
      exact ⟨hBack,trivial⟩
    simpa only [List.append_assoc,List.singleton_append] using hJoin

/-- No extra multiplicity from splicing the two ordered arms across
their genuine closing edge. Starts may agree only at the outer closure;
the interior list retains precisely the two fresh lists. -/
theorem longInjective_fixed_frame_seam_word {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (a b : ℕ)
    (P : List ℕ×List ℕ) (hP : F.Paths a b P) :
    let W := longInjectiveSeamVertices F.rightStart P
    longInjectiveLinkWalk G F.leftStart W ∧ W.length=a+b+1 ∧
      (P.1++P.2.reverse).Nodup ∧
      (∀ z∈P.1++P.2.reverse,z∉F.old) ∧
      ∀ z∈F.leftStart::W,z<N ∧ z≠F.anchor ∧ edge F.anchor z∈G := by
  intro W
  obtain ⟨hA,hB,hSafe,hLA,hLB,hWA,hWB,_,hRim⟩ := hP
  refine ⟨?_,?_,?_,?_,?_⟩
  · change longInjectiveLinkWalk G F.leftStart (P.1++P.2.reverse++[F.rightStart])
    rw [List.append_assoc,longInjective_link_append_exact]
    exact ⟨hWA,longInjective_link_bridge_reverse G _ _ P.2 hWB hRim⟩
  · simp [W,longInjectiveSeamVertices,hA,hB,Nat.add_assoc]
  · apply List.nodup_append.mpr
    exact ⟨hSafe.1,List.nodup_reverse.mpr hSafe.2.1,
      fun z h₁ h₂=>hSafe.2.2.2.2 h₁ (List.mem_reverse.mp h₂)⟩
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hSafe.2.2.1 z h
    · exact hSafe.2.2.2.1 z (List.mem_reverse.mp h)
  · intro z hz
    simp only [W,longInjectiveSeamVertices,List.mem_cons,List.mem_append,List.mem_reverse,
      List.mem_singleton,List.not_mem_nil,or_false] at hz
    rcases hz with h|⟨h|h⟩|h
    · exact hLA z (List.mem_cons.mpr (Or.inl h))
    · exact hLA z (List.mem_cons.mpr (Or.inr h))
    · exact hLB z (List.mem_cons.mpr (Or.inr h))
    · exact hLB z (List.mem_cons.mpr (Or.inl h))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
