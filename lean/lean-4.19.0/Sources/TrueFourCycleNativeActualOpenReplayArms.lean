module

public import TrueFourCycleNativeActualActiveFrame
public import TrueFourCycleNativeLateGenuineAbsorbedReplay
@[expose] public section

/-! A simple actual anchor arm has enrolled spokes throughout it.
At every noninitial arm label the literal birth parents lie in the
same arm plus its anchor. These are statements about the full
registry, even though the arm was read on the rank-trimmed registry. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section

theorem anchorLink_chain_has_ordinary_spokes
    {E : Enrollment} {v r : ℕ} (l : List ℕ)
    (hR : edge v r∈E.ordinary)
    (hC : (r::l).IsChain (ordinaryAnchorLink E v)) :
    ∀ x∈r::l,edge v x∈E.ordinary := by
  induction l generalizing r with
  | nil => simpa using hR
  | cons a l ih =>
    have hh := List.isChain_cons_cons.mp hC
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hR
    · exact ih hh.1.2.2.2.2.1 hh.2 x hx

theorem ascending_anchorLink_chain_has_predecessor
    {E : Enrollment} {v r x : ℕ} (l : List ℕ)
    (hC : (r::l).IsChain (ascendingAnchorLink E v)) (hx : x∈l) :
    ∃ a∈r::l,ascendingAnchorLink E v a x := by
  induction l generalizing r with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a l ih =>
    obtain ⟨hA,hC'⟩ := List.isChain_cons_cons.mp hC
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨r,List.mem_cons_self,hA⟩
    · obtain ⟨b,hB,hX⟩ := ih hC' hx
      exact ⟨b,List.mem_cons_of_mem _ hB,hX⟩

theorem lift_trimmed_ascending_anchorLink
    {m : ℕ} (L : BirthLog m) (R : ℕ)
    (hP : ∀ i,pivotResource (trimBirthLog L R) i∈(trimBirthLog L R).ordinary)
    {v a x : ℕ}
    (h : ascendingAnchorLink (BirthLog.ordinaryOnly (trimBirthLog L R) hP).asEnrollment v a x) :
    ascendingAnchorLink L.asEnrollment v a x := by
  obtain ⟨⟨ha,hx,hax,hVa,hVx,hAx,hSeed⟩,hR⟩ := h
  have lift (f : Edge) (hf : f∈(trimBirthLog L R).ordinary) : f∈L.ordinary :=
    ((trimBirthLog_ordinary_iff L R f).mp hf).1
  exact ⟨⟨ha,hx,hax,lift _ hVa,lift _ hVx,lift _ hAx,hSeed⟩,hR⟩

theorem literal_arm_labels_known_and_parents_retained
    {m : ℕ} (L : BirthLog m) (R : ℕ)
    (hP : ∀ i,pivotResource (trimBirthLog L R) i∈(trimBirthLog L R).ordinary)
    {v r x : ℕ} (hv : L.rank v=0) (hr : L.rank r=0)
    (hR : edge v r∈L.seed)
    (F : SeedAnchoredRimArm (BirthLog.ordinaryOnly (trimBirthLog L R) hP).asEnrollment v r x) :
    (∀ a∈r::F.rest, a∈L.enrolled) ∧
    ∀ a∈F.rest, ∀ b∈L.backSlots a, b=v∨b∈r::F.rest := by
  classical
  let A := BirthLog.ordinaryOnly (trimBirthLog L R) hP
  have hSpokes := anchorLink_chain_has_ordinary_spokes F.rest
    (show edge v r∈A.ordinary from Finset.mem_union_left _ hR) F.edges
  refine ⟨fun a ha=>endpoint_enrolled_of_ordinary L
    ((trimBirthLog_ordinary_iff L R _).mp (hSpokes a ha)).1 (by simp),?_⟩
  intro a ha b hb
  have hC := ordinaryAnchorLink_simple_from_rank_zero
    (show A.rank v=0 from hv) (show A.rank r=0 from hr) F.rest F.edges F.simple
  obtain ⟨w,hw,hWA⟩ := ascending_anchorLink_chain_has_predecessor F.rest hC ha
  have hPSlots : L.backSlots a={v,w} :=
    ordinary_anchor_link_is_two_actual_backslots hv (lift_trimmed_ascending_anchorLink L R hP hWA)
  rw [hPSlots,Finset.mem_insert,Finset.mem_singleton] at hb
  exact hb.elim Or.inl (fun eq=>Or.inr (eq.symm ▸ hw))

end
end JSP960.TrueFourCycle

