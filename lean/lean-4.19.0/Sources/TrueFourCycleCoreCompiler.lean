module

public import TrueFourCycleSeparatedCoreReplay
@[expose] public section

/-! Branch clocks can be compiled before the core: the compiler never
uses the acceptance of a core gate. It samples each private lane only
at that gate's position in the original history. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {K V : Type*} [Fintype K] [DecidableEq K] [DecidableEq V]

def privateBranchStep (P F : Finset V) : Finset V :=
  if F ⊆ P then P \ F else P

def bareCoreOffer (root : K ↪ V) (P : Finset V) (F : Finset K) : Bool :=
  decide (∀ i ∈ F, root i ∈ P)

def compileSeparatedCore (root : K ↪ V) :
    Finset V → List (SeparatedCoreEvent K V) → List (Finset K × Bool)
  | _, [] => []
  | P, (.branch _ F)::tail => compileSeparatedCore root (privateBranchStep P F) tail
  | P, (.core F)::tail => (F,bareCoreOffer root P F)::compileSeparatedCore root P tail

omit [Fintype K] in
theorem privateBranchStep_filter_of_local (owner : V → K) (P F : Finset V)
    (i j : K) (hF : ∀ v ∈ F, owner v = i) :
    (privateBranchStep P F).filter (fun v => owner v = j) =
      if i = j then privateBranchStep (P.filter (fun v => owner v = j)) F
      else P.filter (fun v => owner v = j) := by
  by_cases hij : i = j
  · subst j
    have hSub : F ⊆ P ↔ F ⊆ P.filter (fun v => owner v = i) := by
      constructor
      · intro h v hv
        exact Finset.mem_filter.mpr ⟨h hv,hF v hv⟩
      · exact fun h v hv => (Finset.mem_filter.mp (h hv)).1
    by_cases hP : F ⊆ P
    · have hp' := hSub.mp hP
      ext v
      simp [privateBranchStep,hP,hp',and_assoc,and_left_comm,and_comm]
    · have hp' : ¬ F ⊆ P.filter (fun v => owner v = i) :=
        fun h => hP (hSub.mpr h)
      simp [privateBranchStep,hP,hp']
  · ext v
    have hn : owner v = j → v ∉ F := fun h hv => hij ((hF v hv).symm.trans h)
    by_cases hV : owner v = j
    · simp [privateBranchStep,hij,hV]
      split <;> simp [hn hV,hV]
    · simp [privateBranchStep,hij,hV]

def aliveCore (s : SeparatedCoreReplayState K V) : Finset K :=
  Finset.univ \ s.killed

omit [Fintype K] in
theorem separated_core_private_lane (root : K ↪ V) (s : SeparatedCoreReplayState K V)
    (F : Finset K) : (s.core root F).privateLane = s.privateLane := by
  unfold SeparatedCoreReplayState.core
  split <;> rfl

theorem separated_core_alive_step (root : K ↪ V) (s : SeparatedCoreReplayState K V)
    (F : Finset K) :
    aliveCore (s.core root F) =
      effectiveCoreJump Prod.fst Prod.snd (aliveCore s) (F,bareCoreOffer root s.privateLane F) := by
  classical
  have heq : (∀ i ∈ F, i ∉ s.killed ∧ root i ∈ s.privateLane) ↔
      bareCoreOffer root s.privateLane F = true ∧ F ⊆ aliveCore s := by
    simp only [bareCoreOffer,decide_eq_true_eq,aliveCore,Finset.subset_iff,
      Finset.mem_sdiff,Finset.mem_univ,true_and]
    constructor
    · exact fun h => ⟨fun i hi => (h i hi).2,fun i hi => (h i hi).1⟩
    · exact fun h i hi => ⟨h.2 hi,h.1 i hi⟩
  have hBool : (bareCoreOffer root s.privateLane F && decide (F ⊆ aliveCore s)) = true ↔
      (∀ i ∈ F, i ∉ s.killed ∧ root i ∈ s.privateLane) := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using heq.symm
  by_cases hF : ∀ i ∈ F, i ∉ s.killed ∧ root i ∈ s.privateLane
  · rw [SeparatedCoreReplayState.core,if_pos hF]
    unfold effectiveCoreJump
    change aliveCore ⟨s.actual \ F.map root,s.privateLane,s.killed ∪ F⟩ =
      (if (bareCoreOffer root s.privateLane F && decide (F ⊆ aliveCore s)) = true
       then aliveCore s \ F else aliveCore s)
    rw [if_pos (hBool.mpr hF)]
    ext i
    simp [aliveCore,Finset.mem_sdiff,not_or]
  · have hGate := fun h => hF (hBool.mp h)
    simp only [SeparatedCoreReplayState.core,effectiveCoreJump,Prod.fst,Prod.snd,
      if_neg hF,if_neg hGate]

theorem separated_core_replay_alive (root : K ↪ V)
    (ls : List (SeparatedCoreEvent K V)) (s : SeparatedCoreReplayState K V) :
    aliveCore (ls.foldl (separatedReplayStep root) s) =
      effectiveCoreRun Prod.fst Prod.snd (aliveCore s) (compileSeparatedCore root s.privateLane ls) := by
  induction ls generalizing s with
  | nil => rfl
  | cons e ls ih =>
    rw [List.foldl_cons,ih]
    cases e with
    | branch i F => rfl
    | core F =>
      simp only [compileSeparatedCore,separatedReplayStep,separated_core_private_lane,
        effectiveCoreRun,List.foldl_cons]
      rw [separated_core_alive_step]

/-- The core status plus the private-lane value give the true value
at the prescribed exposed boundary, even after intervening branch
events of a killed boundary have been ignored by the physical graph. -/
theorem separated_core_true_boundary
    (owner : V → K) (root : K ↪ V) (hOwn : ∀ i, owner (root i) = i)
    (ls : List (SeparatedCoreEvent K V)) (hLS : ∀ e ∈ ls, e.honest owner)
    (s : SeparatedCoreReplayState K V) (hValid : s.Valid owner root) (i : K) :
    root i ∈ effectiveCoreRun (SeparatedCoreEvent.resources root) (fun _ => true) s.actual ls ↔
      i ∈ effectiveCoreRun Prod.fst Prod.snd (aliveCore s) (compileSeparatedCore root s.privateLane ls) ∧
      root i ∈ (ls.foldl (separatedReplayStep root) s).privateLane := by
  obtain ⟨hFinal,hEq⟩ := separated_replay_exact owner root hOwn ls hLS s hValid
  rw [←hEq,←separated_core_replay_alive]
  exact (hFinal.root_live hOwn i).trans (by simp [aliveCore])

end
end JSP960.TrueFourCycle
