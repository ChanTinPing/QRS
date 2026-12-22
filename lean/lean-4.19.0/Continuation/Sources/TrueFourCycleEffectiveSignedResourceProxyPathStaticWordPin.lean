module

public import TrueFourCycleEffectiveOccupiedRepeatPairFold
public import TrueFourCycleEffectiveUnrestrictedWalkConvolution
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveProxyStaticWordWeight (A : Matrix I I ℝ) {L : ℕ} (u : I) (x : Fin L→I) : ℝ :=
  ∏ j : Fin L,effectiveWalkStep (fun _=>A) u x j 0

omit [Fintype I] [DecidableEq I] in
theorem effective_proxy_static_word_cons (A : Matrix I I ℝ)
    {L : ℕ} (u v : I) (x : Fin L→I) :
    effectiveProxyStaticWordWeight A u (Fin.cons v x)=A u v*effectiveProxyStaticWordWeight A v x := by
  unfold effectiveProxyStaticWordWeight
  rw [Fin.prod_univ_succ,effective_walk_step_cons_zero]
  simp_rw [effective_walk_step_cons_succ]

omit [DecidableEq I] in
theorem effective_proxy_word_sum_cons {L : ℕ} (F : (Fin (L+1)→I)→ℝ) :
    (∑ x,F x)=∑ v : I,∑ x : Fin L→I,F (Fin.cons v x) := by
  calc
    _ = ∑ p : I×(Fin L→I),F ((Fin.consEquiv (fun _ : Fin (L+1)=>I)) p) :=
      ((Fin.consEquiv (fun _ : Fin (L+1)=>I)).sum_comp F).symm
    _ = _ := Fintype.sum_prod_type _

theorem effective_proxy_static_last_succ (L : ℕ) :
    Fin.last (L+1)=(Fin.last L).succ := by apply Fin.ext;simp

/-- Bare-link recursive sums and full supported word enumeration
are exactly the same finite sum, including the endpoint test. -/
theorem effective_proxy_static_word_entry (A : Matrix I I ℝ) (L : ℕ) (u v : I) :
    effectiveOrderedWalkEntry (List.replicate L A) u v=
      ∑ y : Fin L→I, if (Fin.cons (α:=fun _ : Fin (L+1)=>I) u y) (Fin.last L)=v then
        effectiveProxyStaticWordWeight A u y else 0 := by
  induction L generalizing u with
  | zero =>
    simp [List.replicate,effectiveOrderedWalkEntry,effectiveProxyStaticWordWeight]
  | succ L ih =>
    rw [List.replicate_succ,effectiveOrderedWalkEntry,effective_proxy_word_sum_cons]
    apply sum_congr rfl
    intro w _
    rw [ih w,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [effective_proxy_static_last_succ,Fin.cons_succ,effective_proxy_static_word_cons]
    by_cases h : (Fin.cons (α:=fun _ : Fin (L+1)=>I) w x) (Fin.last L)=v <;> simp [h]

set_option maxHeartbeats 6500000 in
/-- Exactly one prescribed position is pinned while enumerating
all bare-link words. This is compatible with a subsequent
equality between two positions; there is no tilted law on labels. -/
theorem effective_proxy_static_word_one_pin (A : Matrix I I ℝ) (L k : ℕ) (hk : k≤L)
    (b u v : I) :
    effectiveWalkPinAt (List.replicate L A) k b u v =
      ∑ y : Fin L→I,
      if (Fin.cons (α:=fun _ : Fin (L+1)=>I) u y) ⟨k,Nat.lt_succ_of_le hk⟩=b ∧ (Fin.cons (α:=fun _ : Fin (L+1)=>I) u y) (Fin.last L)=v then
        effectiveProxyStaticWordWeight A u y else 0 := by
  induction L generalizing k u with
  | zero =>
    have h : k=0 := by omega
    subst k
    by_cases hb : u=b <;> simp [List.replicate,effectiveWalkPinAt,effectiveOrderedWalkEntry,effectiveProxyStaticWordWeight,hb]
  | succ L ih =>
    cases k with
    | zero =>
      rw [effectiveWalkPinAt]
      by_cases hh : u=b
      · rw [ite_eq_left hh,effective_proxy_static_word_entry]
        simp [hh]
      · simp [hh]
    | succ k =>
      rw [List.replicate_succ,effectiveWalkPinAt,effective_proxy_word_sum_cons]
      apply sum_congr rfl
      intro w _
      rw [ih k (by omega) w,mul_sum]
      apply sum_congr rfl
      intro x _
      have hK : (⟨k+1,by omega⟩:Fin ((L+1)+1))=(⟨k,by omega⟩:Fin (L+1)).succ :=
        Fin.ext rfl
      rw [hK,effective_proxy_static_last_succ]
      simp only [Fin.cons_succ,effective_proxy_static_word_cons]
      by_cases h : (Fin.cons (α:=fun _ : Fin (L+1)=>I) w x) ⟨k,by omega⟩=b ∧ (Fin.cons (α:=fun _ : Fin (L+1)=>I) w x) (Fin.last L)=v <;>
        simp [h]

#print axioms effective_proxy_static_word_one_pin
end
end JSP960.TrueFourCycle
