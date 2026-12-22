module

public import TrueFourCycleEffectivePathNativeGate
@[expose] public section

/-! A chronological finite core with deterministic resource lifetimes:
arbitrarily many gates may touch the active focus. Its backward
recursion checks only the resources outside that focus at an earlier
gate mark. The proof uses the first loss of a focus resource and is
not restricted to two branches or two competing gates. -/
namespace JSP960.TrueFourCycle
open scoped List
noncomputable section
variable {G V : Type*} [DecidableEq V]

theorem effectiveCoreJump_subset (support : G→Finset V) (bare : G→Bool)
    (live : Finset V) (g : G) :
    effectiveCoreJump support bare live g⊆live := by
  unfold effectiveCoreJump
  split
  · exact Finset.sdiff_subset
  · exact Finset.Subset.refl _

theorem effectiveCoreRun_subset (support : G→Finset V) (bare : G→Bool)
    (live : Finset V) (order : List G) :
    effectiveCoreRun support bare live order⊆live := by
  induction order generalizing live with
  | nil => exact Finset.Subset.refl _
  | cons g gs ih =>
    exact (ih _).trans (effectiveCoreJump_subset support bare live g)

theorem effectiveCoreRun_prefix_monotone (support : G→Finset V) (bare : G→Bool)
    (live : Finset V) (a b : List G) :
    effectiveCoreRun support bare live (a++b)⊆effectiveCoreRun support bare live a := by
  rw [effectiveCoreRun_append]
  exact effectiveCoreRun_subset _ _ _ _

theorem effectiveCoreRun_focus_first_loss (support : G→Finset V) (bare : G→Bool)
    (live focus : Finset V) (order : List G) (hLive : focus⊆live)
    (hLost : ¬focus⊆effectiveCoreRun support bare live order) :
    ∃ before g after, order=before++g::after ∧ ¬Disjoint (support g) focus ∧
      bare g=true ∧ support g⊆effectiveCoreRun support bare live before := by
  classical
  induction order generalizing live with
  | nil => exact (hLost hLive).elim
  | cons g gs ih =>
    by_cases hKeep : focus⊆effectiveCoreJump support bare live g
    · obtain ⟨before,a,after,hEq,hMeet,hB,hS⟩ := ih _ hKeep hLost
      exact ⟨g::before,a,after,congrArg (g::·) hEq,hMeet,hB,hS⟩
    · have hB : bare g=true ∧ support g⊆live := by
        by_contra hn
        apply hKeep
        have hv : ¬(bare g && decide (support g⊆live))=true := by
          simpa only [Bool.and_eq_true,decide_eq_true_eq] using hn
        rw [effectiveCoreJump,ite_eq_right hv]
        exact hLive
      have hMeet : ¬Disjoint (support g) focus := by
        intro hd
        apply hKeep
        rw [effectiveCoreJump,ite_eq_left (by simp [hB.1,hB.2])]
        intro v hv
        exact Finset.mem_sdiff.mpr ⟨hLive hv,fun hm=>(Finset.disjoint_left.mp hd) hm hv⟩
      exact ⟨[],g,gs,rfl,hMeet,hB⟩

def effectiveFocusAlive (support : G→Finset V) (clock : G→ℝ) (death : V→ℝ)
    (live : Finset V) (order : List G) (focus : Finset V) (t : ℝ) : Prop :=
  (∀ v∈focus,t<death v) ∧ focus⊆effectiveCoreRun support
    (fun g=>decide (∀ v∈support g,clock g<death v))
    live (effectiveScheduledBefore clock t order)

theorem effectiveScheduledBefore_self_prefix (clock : G→ℝ) (a b : List G) (g : G)
    (hs : (a++g::b).Pairwise (fun x y=>clock x<clock y)) :
    effectiveScheduledBefore clock (clock g) (a++g::b)=a := by
  unfold effectiveScheduledBefore
  rw [List.filter_append,List.filter_cons,ite_eq_right (by simp)]
  have ha := (List.pairwise_append.mp hs).2.2
  have hb := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1
  rw [List.filter_eq_self.mpr (fun x hx=>decide_eq_true (ha x hx g List.mem_cons_self))]
  rw [List.filter_eq_nil_iff.mpr (fun x hx hh=>lt_asymm (of_decide_eq_true hh) (hb x hx))]
  simp

set_option maxHeartbeats 900000 in
theorem effective_focus_chronological_recursion
    (support : G→Finset V) (clock : G→ℝ) (death : V→ℝ)
    (live : Finset V) (order : List G) (focus : Finset V) (t : ℝ)
    (hOrd : order.Pairwise (fun g h=>clock g<clock h)) :
    effectiveFocusAlive support clock death live order focus t ↔
      (∀ v∈focus,t<death v) ∧ focus⊆live ∧
      ∀ g∈order,clock g<t → ¬Disjoint (support g) focus →
        ¬effectiveFocusAlive support clock death live order (support g\focus) (clock g) := by
  classical
  let bare (g : G) := decide (∀ v∈support g,clock g<death v)
  let run (ls : List G) := effectiveCoreRun support bare live ls
  let pre := effectiveScheduledBefore clock t order
  constructor
  · rintro ⟨hD,hL⟩
    exact ⟨hD,hL.trans (effectiveCoreRun_subset _ _ _ _),by
      intro g hg ht hTouch hChild
      obtain ⟨before,after,ho⟩ := List.append_of_mem hg
      have hSort := ho ▸ hOrd
      have hPre : pre=before++g::effectiveScheduledBefore clock t after := by
        unfold pre
        rw [ho,effectiveChronological_cut_split clock t before after g ht hSort]
      have hBefore : effectiveScheduledBefore clock (clock g) order=before := by
        rw [ho]; exact effectiveScheduledBefore_self_prefix clock before after g hSort
      have hL' : focus⊆run (before++g::effectiveScheduledBefore clock t after) := by
        change focus⊆run pre at hL
        rwa [←hPre]
      have hLBefore := hL'.trans (effectiveCoreRun_prefix_monotone _ _ _ before _)
      change (∀ v∈support g\focus,clock g<death v) ∧
        support g\focus⊆run (effectiveScheduledBefore clock (clock g) order) at hChild
      rw [hBefore] at hChild
      have hB : bare g=true := by
        apply decide_eq_true
        intro v hv
        by_cases hf : v∈focus
        · exact ht.trans (hD v hf)
        · exact hChild.1 v (Finset.mem_sdiff.mpr ⟨hv,hf⟩)
      have hS : support g⊆run before := by
        intro v hv
        by_cases hf : v∈focus
        · exact hLBefore hf
        · exact hChild.2 (Finset.mem_sdiff.mpr ⟨hv,hf⟩)
      have hPL : focus⊆run (before++[g]) := by
        apply Finset.Subset.trans _ (effectiveCoreRun_prefix_monotone _ _ _ (before++[g])
          (effectiveScheduledBefore clock t after))
        simpa only [List.append_assoc,List.singleton_append] using hL'
      have hCut : run (before++[g])=run before\support g := by
        unfold run
        rw [effectiveCoreRun_append]
        change effectiveCoreJump support bare (effectiveCoreRun support bare live before) g=_
        change support g⊆effectiveCoreRun support bare live before at hS
        simp [effectiveCoreJump,hB,hS]
      have hNow : Disjoint (support g) focus := by
        rw [Finset.disjoint_left]
        intro v hg hv
        have hm := hPL hv
        rw [hCut] at hm
        exact (Finset.mem_sdiff.mp hm).2 hg
      exact hTouch hNow⟩
  · rintro ⟨hD,hLive,hNo⟩
    refine ⟨hD,?_⟩
    change focus⊆run pre
    apply Classical.byContradiction
    intro hLost
    obtain ⟨before,g,after,he,hMeet,hB,hS⟩ :=
      effectiveCoreRun_focus_first_loss support bare live focus pre hLive hLost
    have hgPre : g∈pre := he.symm ▸ List.mem_append_right before List.mem_cons_self
    have hgAll : g∈order := List.mem_of_mem_filter hgPre
    have ht : clock g<t := of_decide_eq_true (List.mem_filter.mp hgPre).2
    have hSort : pre.Pairwise (fun a b=>clock a<clock b) := hOrd.filter _
    have hb : effectiveScheduledBefore clock (clock g) pre=before := by
      rw [he]; exact effectiveScheduledBefore_self_prefix clock before after g (he ▸ hSort)
    have hbAll : effectiveScheduledBefore clock (clock g) order=before := by
      rw [←hb]
      unfold pre effectiveScheduledBefore
      rw [List.filter_filter]
      apply List.filter_congr
      intro a _
      by_cases ha : clock a<clock g
      · simp [ha,ha.trans ht]
      · simp [ha]
    apply hNo g hgAll ht hMeet
    refine ⟨?_,?_⟩
    · intro v hv
      exact (of_decide_eq_true hB : ∀ v∈support g,clock g<death v) v (Finset.mem_sdiff.mp hv).1
    · change support g\focus⊆run (effectiveScheduledBefore clock (clock g) order)
      rw [hbAll]
      exact Finset.sdiff_subset.trans hS

theorem effectiveScheduledBefore_card_strict
    {G : Type*} (clock : G→ℝ) (order : List G)
    (hs : order.Pairwise (fun x y=>clock x<clock y))
    (g : G) (hg : g∈order) {t : ℝ} (ht : clock g<t) :
    (effectiveScheduledBefore clock (clock g) order).length <
      (effectiveScheduledBefore clock t order).length := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hg
  rw [effectiveScheduledBefore_self_prefix clock a b g hs,
    effectiveChronological_cut_split clock t a b g ht hs]
  simp

end
end JSP960.TrueFourCycle

