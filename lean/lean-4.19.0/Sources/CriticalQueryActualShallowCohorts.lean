module

public import CriticalQueryActualCanonicalRareTail
public import CriticalQueryActualCohortBook
@[expose] public section

/-! Count those genuine steps for which the cohort archive is still
too shallow for a fixed number of spectral unfoldings. Each restart
buys at most 1+M+...+M^(s-1) shallow pops when every birth batch
has size at most M. -/
namespace JSP960.CriticalQuery.FIFO
open Finset
variable {V : Type*}

def shallowBudget (M : ℕ) : ℕ→ℕ
  | 0 => 0
  | s+1 => 1+M*shallowBudget M s

def shallowCredit (M s : ℕ) (Q : Queue V) : ℕ :=
  Q.current.length*shallowBudget M (s-Q.generation)+
    Q.next.length*shallowBudget M (s-(Q.generation+1))

theorem shallowCredit_pop (M s : ℕ) (Q : Queue V)
    (x : V) (old born : List V) (hX : Q.current=x::old) (hM : born.length≤M) :
    shallowCredit M s (afterPop Q born)+(if Q.generation<s then 1 else 0)
      ≤shallowCredit M s Q := by
  have hCore : born.length*shallowBudget M (s-(Q.generation+1))+
      (if Q.generation<s then 1 else 0)≤shallowBudget M (s-Q.generation) := by
    by_cases h : Q.generation<s
    · have hEq : s-Q.generation=(s-(Q.generation+1))+1 := by omega
      rw [if_pos h,hEq,shallowBudget]
      have hu := Nat.mul_le_mul_right (shallowBudget M (s-(Q.generation+1))) hM
      omega
    · have h0 : s-Q.generation=0 := by omega
      have h1 : s-(Q.generation+1)=0 := by omega
      simp [h,shallowBudget,h0,h1]
  cases Q with
  | mk gen curr next =>
    change curr=x::old at hX
    subst curr
    cases old with
    | nil =>
      simp only [shallowCredit,afterPop,List.isEmpty_nil,if_true,List.length_append,List.length_nil,
        List.length_cons,zero_mul,zero_add,add_zero,one_mul] at *
      rw [Nat.add_mul]
      omega
    | cons y rest =>
      simp only [shallowCredit,afterPop,List.isEmpty_cons,Bool.false_eq_true,if_false,
        List.length_append,List.length_cons,Nat.add_mul,one_mul]
      change born.length*shallowBudget M (s-(gen+1))+(if gen<s then 1 else 0)≤
        shallowBudget M (s-gen) at hCore
      omega

end JSP960.CriticalQuery.FIFO

namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}

def shallowPopIndices (C : TrueChronology G P S K) (s n : ℕ) : Finset ℕ :=
  (range n).filter (fun i=>i∈C.popIndices ∧ (C.state i).queue.generation<s)

theorem actual_shallow_pop_count (C : TrueChronology G P S K) (M s n : ℕ) (hn : n≤K)
    (hM : ∀ i<K,(C.births i).card≤M) :
    (C.shallowPopIndices s n).card+shallowCredit M s (C.state n).queue≤
      (C.state n).roots.card*shallowBudget M s := by
  have hStep (i : ℕ) (hi : i<K) :
      shallowCredit M s (C.state (i+1)).queue+
        (if i∈C.popIndices ∧ (C.state i).queue.generation<s then 1 else 0)+
      ((C.state i).roots.card*shallowBudget M s)
      ≤shallowCredit M s (C.state i).queue+((C.state (i+1)).roots.card*shallowBudget M s) := by
    have h := C.transitions i hi
    have hM' := hM i hi
    have hr := C.root_pending i hi.le
    generalize hA : C.state i=F at h hr
    generalize hZ : C.obs i=z at h
    generalize hNext : C.state (i+1)=U at h
    cases h with
    | pop x old hX born hN hBo =>
      have hPop : i∈C.popIndices := by simp [popIndices,hi,hA,active,hX]
      have hB : born.length≤M := by
        simpa only [births,hZ,observationBirth,List.toFinset_card_of_nodup hN] using hM'
      simp only [hA,hNext,actualPop,hPop,true_and]
      apply Nat.add_le_add_right
      exact shallowCredit_pop M s F.queue x old born hX hB
    | restart x hE hRet hD =>
      have hp : i∉C.popIndices := by simp [popIndices,hA,hE]
      have hNew : x∉F.roots := by
        intro hx
        obtain h|h := hr x hx
        · exact hD h
        · rw [hE] at h
          cases h
      simp only [hA,hNext,actualRestart,hp,false_and,if_false,add_zero,
        card_insert_of_not_mem hNew,Nat.add_mul,one_mul,shallowCredit,afterRestart,
        List.length_cons,List.length_nil,zero_add,one_mul,zero_mul,add_zero,Nat.sub_zero]
      omega
  induction n with
  | zero => simp [C.initial,initialState,shallowPopIndices,shallowCredit]
  | succ n ih =>
    have hK : n<K := by omega
    have he := ih hK.le
    have hs := hStep n hK
    have hCount : (C.shallowPopIndices s (n+1)).card = (C.shallowPopIndices s n).card+
        if n∈C.popIndices ∧ (C.state n).queue.generation<s then 1 else 0 := by
      simp only [shallowPopIndices,range_succ,filter_insert]
      split
      · rw [card_insert_of_not_mem]
        simp
      · simp
    omega

#print axioms actual_shallow_pop_count
end
end JSP960.CriticalQuery.FixedSample.TrueChronology
