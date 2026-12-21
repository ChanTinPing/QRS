module

public import SATEnergyFixedWindowAtomBridge
@[expose] public section

/-! The clock's intrinsic clause ball is precisely the physical
clause tree stopped at generation sum(caps)+1. Its final variables
have addresses of exactly that length and still carry all hard marks. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 220000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput

def generation : PhysicalRootClause → ℕ
  | none => 0
  | some (v,_,_) => v.2.length+1

theorem depth_port (c : PhysicalRootClause) (j : Fin 3) :
    (namedRootPort c j).1.2.length ≤ generation c ∧
    generation c ≤ (namedRootPort c j).1.2.length + 1 := by
  rcases c with _|⟨v,s,k⟩
  · simp [generation,namedRootPort]
  simp only [generation,namedRootPort]
  split <;> simp

theorem depth_ball (x : RootClauseScene) (a : Fin 3) (n : ℕ) (c : PhysicalRootClause)
    (h : c ∈ (blankActualClock x).clauseBall (a,[]) n) :
    rootClauseExists x.1 c ∧ generation c ≤ n+1 := by
  induction n generalizing c with
  | zero =>
    obtain ⟨hc,i,hi⟩ := h
    refine ⟨hc,?_⟩
    have hh := (depth_port c i).2
    change (namedRootPort c i).1=(a,[]) at hi
    rw [hi] at hh
    exact hh
  | succ n ih =>
    rcases h with hc|⟨d,hd,hc,i,j,hij⟩
    · exact ⟨(ih c hc).1, Nat.le_succ_of_le (ih c hc).2⟩
    refine ⟨hc,?_⟩
    have hi := (depth_port d i).1
    change (namedRootPort d i).1 = (namedRootPort c j).1 at hij
    rw [hij] at hi
    exact (depth_port c j).2.trans (Nat.succ_le_succ (hi.trans (ih d hd).2))

theorem ancestor_ball (x : RootClauseScene) (a : Fin 3) (u : TapeAddress)
    (s : Bool) (j : ℕ) (h : rootClauseExists x.1 (some ((a,u),s,j))) :
    some ((a,u),s,j) ∈ (blankActualClock x).clauseBall (a,[]) u.length := by
  induction u using List.reverseRecOn generalizing s j with
  | nil => exact ⟨h,0,rfl⟩
  | append_singleton u z ih =>
    obtain ⟨b,k,t⟩ := z
    have ha := h.1
    change u++[(b,k,t)] ∈ boundedAddresses (u++[(b,k,t)]).length (tripleBareAt x.1 a) at ha
    rw [List.length_append,List.length_singleton] at ha
    have hc : rootClauseExists x.1 (some ((a,u),b,k)) :=
      (append_mem_boundedAddresses _ _ _).1 ha
    rw [List.length_append,List.length_singleton,clauseBall]
    refine Or.inr ⟨_,ih b k hc,h,if t then 2 else 1,0,?_⟩
    cases t <;> rfl

theorem true_member (x : RootClauseScene) (caps : List ℕ) (c : PhysicalRootClause) :
    c ∈ trueClockWindow x caps ↔ rootClauseExists x.1 c ∧ generation c ≤ caps.sum+1 := by
  rw [trueClockWindow,Finset.mem_union,Finset.mem_singleton,Finset.mem_biUnion]
  simp only [Finset.mem_univ,true_and,treeFiniteClauseBall_exact]
  constructor
  · rintro (rfl|⟨i,hi⟩)
    · exact ⟨trivial,Nat.zero_le _⟩
    exact depth_ball x i _ _ hi
  rintro ⟨hc,hd⟩
  rcases c with _|⟨⟨a,u⟩,s,j⟩
  · exact Or.inl rfl
  exact Or.inr ⟨a,(blankActualClock x).ball_mono _ (Nat.le_of_succ_le_succ hd)
    (ancestor_ball x a u s j hc)⟩

theorem true_variables (x : RootClauseScene) (caps : List ℕ) (v : PhysicalRootVariable) :
    v ∈ (blankActualClock x).storedVars (trueClockWindow x caps) ∅ ↔
      rootVariableExists x.1 v ∧ v.2.length ≤ caps.sum+1 := by
  simp only [storedVars,Finset.mem_union,Finset.notMem_empty,false_or,Finset.mem_biUnion,
    Finset.mem_image,Finset.mem_univ,true_and,true_member]
  constructor
  · rintro ⟨c,⟨hc,hd⟩,i,rfl⟩
    exact ⟨namedRootPort_exists hc i, (depth_port c i).1.trans hd⟩
  rcases v with ⟨a,u⟩
  induction u using List.reverseRecOn with
  | nil =>
    intro _
    exact ⟨none,⟨trivial,Nat.zero_le _⟩,a,rfl⟩
  | append_singleton u z _ =>
    obtain ⟨b,k,t⟩ := z
    rintro ⟨ha,hd⟩
    change u++[(b,k,t)] ∈ boundedAddresses (u++[(b,k,t)]).length (tripleBareAt x.1 a) at ha
    change (u++[(b,k,t)]).length ≤ _ at hd
    rw [List.length_append,List.length_singleton] at ha hd
    refine ⟨some ((a,u),b,k),⟨(append_mem_boundedAddresses _ _ _).1 ha,hd⟩,
      if t then 2 else 1,?_⟩
    cases t <;> rfl

def actual (x : RootClauseScene) (caps : List ℕ) :=
  (blankActualClock x).storedClock (trueClockWindow x caps) ∅
abbrev centre (x : RootClauseScene) (caps : List ℕ) : {c // c∈trueClockWindow x caps} :=
  ⟨none,trueClockWindow_root x caps⟩

theorem fits_of_sketch (x : RootClauseScene) (caps : List ℕ) (l : Trace)
    (s : Sketch (actual x caps) (centre x caps) l) : Fits caps x l := by
  intro L N h
  exact ⟨s.toMatch h (fun i => ((true_member x caps i.val).1 i.property).1)⟩

#print axioms fits_of_sketch
#print axioms true_member
#print axioms true_variables
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end
