module

public import TrueFourCycleIndependentOffShortTrueRootForkActualArms
public import TrueFourCycleIndependentOffShortSoleAliasActualWheelSeedHost
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Rim read in the order of the first arm backwards, followed by
the second arm forwards. The common root neighbor occurs only once;
the closing edge is the original marked seam, not a shared birth. -/
def offShortRootForkRim (s : ℕ) (A B : List ℕ) : List ℕ :=
  (s::A).reverse++B

theorem off_short_true_root_fork_rim_path (s : ℕ) (A B : List ℕ) :
    offShortAliasRimPathEdges (offShortRootForkRim s A B)=
      offShortAliasRimPathEdges (s::A)∪offShortAliasRimPathEdges (s::B) := by
  unfold offShortRootForkRim
  rw [off_short_alias_rim_path_append_at_last _ _ s (by simp),
    off_short_alias_rim_path_reverse]

theorem off_short_true_root_fork_rim_injective
    (s t : ℕ) (A B A' B' : List ℕ) (h : A.length=A'.length)
    (hEq : offShortRootForkRim s A B=offShortRootForkRim t A' B') :
    s=t ∧ A=A' ∧ B=B' := by
  unfold offShortRootForkRim at hEq
  have hLen : (s::A).reverse.length=(t::A').reverse.length := by simp [h]
  have hFirst := congrArg (List.take (s::A).reverse.length) hEq
  rw [List.take_left,hLen,List.take_left] at hFirst
  have hRest := List.append_cancel_left (hFirst ▸ hEq)
  have hRaw := congrArg List.reverse hFirst
  simp only [List.reverse_reverse] at hRaw
  exact ⟨(List.cons.inj hRaw).1,(List.cons.inj hRaw).2,hRest⟩

/-- The native root, the two native path arms, and the closing edge
are in the same accepted host. No closed-cycle witness is paid twice. -/
theorem off_short_true_root_fork_rim_seed_live
    (N : ℕ) (G : Graph) (x s y z : ℕ) (A B : List ℕ) (W V : DegreeGateWord)
    (hRoot : edge x s∈G.toFinset)
    (hA : OffShortAliasRimTrace x s A W) (hB : OffShortAliasRimTrace x s B V)
    (hW : ∀ q∈W,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hV : ∀ q∈V,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hxA : x∉s::A) (hxB : x∉s::B)
    (hAEnd : (s::A).getLast?=some y) (hBEnd : (s::B).getLast?=some z)
    (hSeam : edge y z∈G.toFinset) :
    let R := offShortRootForkRim s A B
    R.head?=some y ∧ R.getLast?=some z ∧
      insert (edge y z) (offShortAliasRimPathEdges R)∪(R.toFinset.image (edge x))⊆G.toFinset := by
  intro R
  obtain ⟨hPA,hSA⟩ := off_short_actual_rim_path_in_host N G x s A W hA hW hRoot hxA
  obtain ⟨hPB,hSB⟩ := off_short_actual_rim_path_in_host N G x s B V hB hV hRoot hxB
  refine ⟨?_,?_,Finset.union_subset ?_ ?_⟩
  · have hh : (s::A).reverse.head?=some y := by
      rw [List.head?_reverse]
      exact hAEnd
    cases hL : (s::A).reverse with
    | nil => simp [hL] at hh
    | cons u L => simpa [R,offShortRootForkRim,hL] using hh
  · cases B with
    | nil =>
      have hz : s=z := by simpa using hBEnd
      simp [R,offShortRootForkRim,hz]
    | cons b B =>
      simpa [R,offShortRootForkRim] using hBEnd
  · rw [off_short_true_root_fork_rim_path]
    exact Finset.insert_subset_iff.mpr ⟨hSeam,Finset.union_subset hPA hPB⟩
  · intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    rcases List.mem_append.mp (List.mem_toFinset.mp hv) with hv|hv
    · exact hSA (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_reverse.mp hv)))
    · exact hSB (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hv)))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
