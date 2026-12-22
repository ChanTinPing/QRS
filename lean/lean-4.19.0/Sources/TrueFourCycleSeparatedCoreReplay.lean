module

public import TrueFourCycleEffectiveCoreChronology
@[expose] public section

/-! Deterministic replay for uniquely attached branches. The private
branch states are advanced even after a boundary is killed by a
core gate, but those dead branches can no longer affect any other
boundary. The core observes the private state only at a gate's own
mark. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {K V : Type*} [DecidableEq K] [DecidableEq V]

structure SeparatedCoreReplayState (K V : Type*) where
  actual : Finset V
  privateLane : Finset V
  killed : Finset K

def SeparatedCoreReplayState.Valid (s : SeparatedCoreReplayState K V)
    (owner : V → K) (root : K ↪ V) : Prop :=
  (∀ v, owner v ∉ s.killed → (v ∈ s.actual ↔ v ∈ s.privateLane)) ∧
  (∀ i ∈ s.killed, root i ∉ s.actual)

omit [DecidableEq V] in
theorem SeparatedCoreReplayState.Valid.root_live
    {s : SeparatedCoreReplayState K V} {owner : V → K} {root : K ↪ V}
    (h : s.Valid owner root) (hOwn : ∀ i, owner (root i) = i) (i : K) :
    root i ∈ s.actual ↔ i ∉ s.killed ∧ root i ∈ s.privateLane := by
  by_cases hi : i ∈ s.killed
  · simp [hi,h.2 i hi]
  · simpa only [hi,not_false_eq_true,true_and] using h.1 (root i) (by rwa [hOwn])

def SeparatedCoreReplayState.branch (s : SeparatedCoreReplayState K V)
    (F : Finset V) : SeparatedCoreReplayState K V :=
  ⟨if F ⊆ s.actual then s.actual \ F else s.actual,
   if F ⊆ s.privateLane then s.privateLane \ F else s.privateLane,
   s.killed⟩

omit [DecidableEq K] in
theorem SeparatedCoreReplayState.Valid.branch
    {s : SeparatedCoreReplayState K V} {owner : V → K} {root : K ↪ V}
    (h : s.Valid owner root) (i : K) (F : Finset V)
    (hF : ∀ v ∈ F, owner v = i) : (s.branch F).Valid owner root := by
  constructor
  · intro v hv
    change owner v ∉ s.killed at hv
    have hOld := h.1 v hv
    by_cases hvF : v ∈ F
    · have hi : i ∉ s.killed := (hF v hvF) ▸ hv
      have hSame : F ⊆ s.actual ↔ F ⊆ s.privateLane := by
        constructor <;> intro hs w hw
        · exact (h.1 w ((hF w hw).symm ▸ hi)).mp (hs hw)
        · exact (h.1 w ((hF w hw).symm ▸ hi)).mpr (hs hw)
      by_cases hs : F ⊆ s.actual
      · have ht := hSame.mp hs
        simp [SeparatedCoreReplayState.branch, hs, ht, hvF]
      · have ht : ¬ F ⊆ s.privateLane := fun hP => hs (hSame.mpr hP)
        simpa [SeparatedCoreReplayState.branch, hs, ht] using hOld
    · simp only [SeparatedCoreReplayState.branch]
      split <;> split <;> simp [hvF,hOld]
  · intro j hj
    have hn := h.2 j hj
    simp only [SeparatedCoreReplayState.branch]
    split <;> simp [hn]

def SeparatedCoreReplayState.core (s : SeparatedCoreReplayState K V)
    (root : K ↪ V) (F : Finset K) : SeparatedCoreReplayState K V :=
  if (∀ i ∈ F, i ∉ s.killed ∧ root i ∈ s.privateLane) then
    ⟨s.actual \ F.map root,s.privateLane,s.killed ∪ F⟩
  else s

theorem SeparatedCoreReplayState.Valid.core_actual
    {s : SeparatedCoreReplayState K V} {owner : V → K} {root : K ↪ V}
    (h : s.Valid owner root) (hOwn : ∀ i, owner (root i) = i) (F : Finset K) :
    (s.core root F).actual = if F.map root ⊆ s.actual then
      s.actual \ F.map root else s.actual := by
  classical
  have hEq : (∀ i ∈ F, i ∉ s.killed ∧ root i ∈ s.privateLane) ↔
      F.map root ⊆ s.actual := by
    constructor
    · intro hF v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
      exact (h.root_live hOwn i).mpr (hF i hi)
    · intro hF i hi
      exact (h.root_live hOwn i).mp (hF (Finset.mem_map.mpr ⟨i,hi,rfl⟩))
  simp only [SeparatedCoreReplayState.core,hEq]
  split <;> rfl

theorem SeparatedCoreReplayState.Valid.core
    {s : SeparatedCoreReplayState K V} {owner : V → K} {root : K ↪ V}
    (h : s.Valid owner root) (hOwn : ∀ i, owner (root i) = i) (F : Finset K) :
    (s.core root F).Valid owner root := by
  classical
  unfold SeparatedCoreReplayState.core
  split
  · constructor
    · intro v hv
      change owner v ∉ s.killed ∪ F at hv
      have hNv : v ∉ F.map root := by
        intro hh
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hh
        rw [hOwn] at hv
        exact hv (Finset.mem_union_right _ hi)
      have hN : owner v ∉ s.killed := fun hM => hv (Finset.mem_union_left _ hM)
      simpa only [Finset.mem_sdiff,hNv,not_false_eq_true,and_true] using h.1 v hN
    · intro i hi
      change i ∈ s.killed ∪ F at hi
      rcases Finset.mem_union.mp hi with hOld|hNew
      · simp [h.2 i hOld]
      · have hm : root i ∈ F.map root := Finset.mem_map.mpr ⟨i,hNew,rfl⟩
        exact fun rLive => (Finset.mem_sdiff.mp rLive).2 hm
  · exact h

inductive SeparatedCoreEvent (K V : Type*) where
  | branch (owner : K) (support : Finset V)
  | core (boundary : Finset K)

def SeparatedCoreEvent.honest (owner : V → K) : SeparatedCoreEvent K V → Prop
  | .branch i F => ∀ v ∈ F, owner v = i
  | .core _ => True

def SeparatedCoreEvent.resources (root : K ↪ V) : SeparatedCoreEvent K V → Finset V
  | .branch _ F => F
  | .core F => F.map root

def separatedReplayStep (root : K ↪ V)
    (s : SeparatedCoreReplayState K V) (e : SeparatedCoreEvent K V) :
    SeparatedCoreReplayState K V :=
  match e with
  | .branch _ F => s.branch F
  | .core F => s.core root F

theorem separatedReplayStep_valid_actual
    (owner : V → K) (root : K ↪ V) (hOwn : ∀ i, owner (root i) = i)
    (s : SeparatedCoreReplayState K V) (h : s.Valid owner root)
    (e : SeparatedCoreEvent K V) (he : e.honest owner) :
    (separatedReplayStep root s e).Valid owner root ∧
    (separatedReplayStep root s e).actual =
      effectiveCoreJump (SeparatedCoreEvent.resources root) (fun _ => true) s.actual e := by
  cases e with
  | branch i F =>
    refine ⟨h.branch i F he, ?_⟩
    by_cases hSub : F ⊆ s.actual <;>
      simp [separatedReplayStep,SeparatedCoreReplayState.branch,SeparatedCoreEvent.resources,
        effectiveCoreJump,hSub]
  | core F =>
    refine ⟨h.core hOwn F, ?_⟩
    have hh := h.core_actual hOwn F
    by_cases hSub : F.map root ⊆ s.actual <;>
      simpa [separatedReplayStep,SeparatedCoreEvent.resources,effectiveCoreJump,hSub] using hh

theorem separated_replay_exact
    (owner : V → K) (root : K ↪ V) (hOwn : ∀ i, owner (root i) = i)
    (ls : List (SeparatedCoreEvent K V)) (hLS : ∀ e ∈ ls, e.honest owner)
    (s : SeparatedCoreReplayState K V) (hValid : s.Valid owner root) :
    let final := ls.foldl (separatedReplayStep root) s
    final.Valid owner root ∧ final.actual =
      effectiveCoreRun (SeparatedCoreEvent.resources root) (fun _ => true) s.actual ls := by
  induction ls generalizing s with
  | nil => exact ⟨hValid,rfl⟩
  | cons e ls ih =>
    obtain ⟨hStep,hA⟩ := separatedReplayStep_valid_actual owner root hOwn s hValid e
      (hLS e List.mem_cons_self)
    obtain ⟨hFinal,hR⟩ := ih (fun e he => hLS e (List.mem_cons_of_mem _ he)) _ hStep
    refine ⟨hFinal,?_⟩
    change (ls.foldl (separatedReplayStep root) (separatedReplayStep root s e)).actual =
      effectiveCoreRun (SeparatedCoreEvent.resources root) (fun _ => true)
        (effectiveCoreJump (SeparatedCoreEvent.resources root) (fun _ => true) s.actual e) ls
    rwa [← hA]

end
end JSP960.TrueFourCycle
