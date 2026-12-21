module

public import BookPrivateCavityBFLForwardSideJump
public import BookPrivateCavityBFLForwardSideFullCore
public import RemovalTerminalLawEarlyTrackingBFLOuterTail
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

theorem rootedExtLoss_roster_mono {X : Type*} (A B : Finset X) (S : X→Finset Edge)
    (hAB : A⊆B) (g : Graph) (hNd : g.Nodup) (t : Offer) :
    rootedExtLoss A S g t ≤ rootedExtLoss B S g t := by
  classical
  have hc (R : Finset X) : rootedExtLoss R S g t =
      (((liveRootedExtensions R S g).filter (fun f => ∃ e∈S f,e∈t.edges)).card:ℝ) := by
    unfold rootedExtLoss rootedExtCount
    rw [liveRootedExtensions_after R S g hNd t]
    have he := Finset.card_filter_add_card_filter_not (s := liveRootedExtensions R S g)
      (fun f => ∀ e∈S f,e∉t.edges)
    have he' : ((liveRootedExtensions R S g).filter (fun f => ∀ e∈S f,e∉t.edges)).card +
      ((liveRootedExtensions R S g).filter (fun f => ∃ e∈S f,e∈t.edges)).card =
        (liveRootedExtensions R S g).card := by simpa only [not_forall,not_not,exists_prop] using he
    have h := (show (((liveRootedExtensions R S g).filter (fun f => ∀ e∈S f,e∉t.edges)).card:ℝ) +
      (((liveRootedExtensions R S g).filter (fun f => ∃ e∈S f,e∈t.edges)).card:ℝ) =
        ((liveRootedExtensions R S g).card:ℝ) from by exact_mod_cast he')
    linarith only [h]
  rw [hc A,hc B]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro f hf
  simp only [liveRootedExtensions,Finset.mem_filter] at hf ⊢
  exact ⟨⟨hAB hf.1.1,hf.1.2⟩,hf.2⟩

theorem side_subset_actual_deletion_jump_bound {j N : ℕ} (F : ForwardSideFan j)
    (root : ℕ→Fin N) (A : Finset (Fin (j+1)→Fin N))
    (hA : A⊆sideCoreRoster F root)
    (g : Graph) (hNd : g.Nodup) (t : Offer) (B : ℝ) (hB : 0≤B)
    (hPins : ∀ (i : Fin (j+1)) (tip : Fin N),
      rootedExtCount (sidePinnedRoster F root i tip) (sideImageTests F root) g≤B) :
    rootedExtLoss A (sideImageTests F root) g t ≤ 3*((j+1:ℕ):ℝ)*B :=
  (rootedExtLoss_roster_mono A _ _ hA g hNd t).trans
    (side_actual_deletion_jump_bound F root g hNd t B hB (fun i t _ => hPins i t))

noncomputable def sideFullRoster {j N : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (root : ℕ→Fin N) : Finset (Fin (j+1)→Fin N) := by
  classical
  exact (sideCoreRoster F root).filter
    (fun f => Set.InjOn (fun i => (sideAssignment F root f i).val)
      (I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label : Finset ℕ))

theorem sideFullRoster_mem_iff {j N : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N) (f : Fin (j+1)→Fin N) :
    f∈sideFullRoster F I root ↔
    Set.InjOn (fun i => (sideAssignment F root f i).val)
      (I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label : Finset ℕ) := by
  classical
  simp only [sideFullRoster,sideCoreRoster,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply h.mono
  intro x hx
  rw [ForwardSideFan.vertices] at hx
  rcases Finset.mem_union.mp hx with hR | hF
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hR
    apply Finset.mem_union_left
    rcases hR with rfl|rfl|rfl
    exacts [hI.1,hI.2.1,hI.2.2.1]
  · exact Finset.mem_union_right _ hF

end JSP960.BookPrivateCavity

