module

public import TrueFourCycleEffectiveSignedResourceProxyPathStaticWordPin
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem effective_proxy_repeat_at_zero (A : Matrix I I ℝ)
    (L j : ℕ) (hj : j≤L) (b u v : I) :
    effectiveWalkRepeatPair (List.replicate L A) 0 j b u v =
      ∑ y : Fin L→I,if u=b∧(Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨j,by omega⟩=b∧
          (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (Fin.last L)=v then effectiveProxyStaticWordWeight A u y else 0 := by
  rw [effectiveWalkRepeatPair]
  by_cases h : u=b
  · rw [ite_eq_left h,effective_proxy_static_word_one_pin _ _ _ hj]
    simp only [h,true_and]
  · simp [h]

set_option maxHeartbeats 8500000 in
/-- Two positions in the same bare word are pinned to the same
label. The second index is the distance, and the close has not
yet been removed or weighted. -/
theorem effective_proxy_static_word_two_pins (A : Matrix I I ℝ)
    (L i j : ℕ) (hij : i+j≤L) (b u v : I) :
    effectiveWalkRepeatPair (List.replicate L A) i j b u v =
      ∑ y : Fin L→I,if (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i,by omega⟩=b∧
          (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i+j,by omega⟩=b∧
          (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (Fin.last L)=v then effectiveProxyStaticWordWeight A u y else 0 := by
  induction L generalizing i u with
  | zero =>
    have hi : i=0 := by omega
    subst i
    simpa only [Nat.zero_add,Fin.mk_zero,Fin.cons_zero] using
      effective_proxy_repeat_at_zero A 0 j (by omega) b u v
  | succ L ih =>
    cases i with
    | zero =>
      simpa only [Nat.zero_add,Fin.mk_zero,Fin.cons_zero] using
        effective_proxy_repeat_at_zero A (L+1) j (by omega) b u v
    | succ i =>
      rw [List.replicate_succ,effectiveWalkRepeatPair,effective_proxy_word_sum_cons]
      apply sum_congr rfl
      intro w _
      rw [ih i (by omega) w,mul_sum]
      apply sum_congr rfl
      intro x _
      have hi : (⟨i+1,by omega⟩:Fin (L+1+1))=(⟨i,by omega⟩:Fin (L+1)).succ :=
        Fin.ext rfl
      have hj : (⟨i+1+j,by omega⟩:Fin (L+1+1))=(⟨i+j,by omega⟩:Fin (L+1)).succ :=
        Fin.ext (by simp;omega)
      rw [hi,hj,effective_proxy_static_last_succ]
      simp only [Fin.cons_succ,effective_proxy_static_word_cons]
      by_cases H : (Fin.cons (α:=fun _ : Fin (L+1) => I) w x) ⟨i,by omega⟩=b ∧ (Fin.cons (α:=fun _ : Fin (L+1) => I) w x) ⟨i+j,by omega⟩=b ∧
          (Fin.cons (α:=fun _ : Fin (L+1) => I) w x) (Fin.last L)=v <;> simp [H]

private theorem effective_proxy_repeat_sum_label (A : Matrix I I ℝ)
    (L i j : ℕ) (hij : i+j≤L) (u v : I) :
    (∑ b,effectiveWalkRepeatPair (List.replicate L A) i j b u v) =
      ∑ y : Fin L→I,if (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i,by omega⟩=(Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i+j,by omega⟩∧
          (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (Fin.last L)=v then effectiveProxyStaticWordWeight A u y else 0 := by
  simp_rw [effective_proxy_static_word_two_pins A L i j hij]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  let a := (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (⟨i,by omega⟩:Fin (L+1))
  let b := (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (⟨i+j,by omega⟩:Fin (L+1))
  let c := (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (Fin.last L)
  change (∑ z,if a=z∧b=z∧c=v then _ else 0)=(if a=b∧c=v then _ else 0)
  rw [sum_eq_single a]
  · by_cases h : a=b
    · simp [h]
    · simp [h,Ne.symm h]
  · intro z _ hz
    simp [Ne.symm hz]
  · intro h
    exact (h (mem_univ _)).elim

/-- Keep the true close when collapsing a repeated-word count to
its two loops. This converts literal Fin-labelled words to the
already-established exact closed repeat entry algebra. -/
theorem effective_proxy_static_repeat_closed_exact (A : Matrix I I ℝ)
    (L i j : ℕ) (hij : i+j≤L) :
    (∑ u : I,∑ y : Fin L→I,
      if (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i,by omega⟩=(Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i+j,by omega⟩ then
        A ((Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (Fin.last L)) u*effectiveProxyStaticWordWeight A u y else 0)=
      ∑ u,∑ v,∑ b,A v u*effectiveWalkRepeatPair (List.replicate L A) i j b u v := by
  apply sum_congr rfl
  intro u _
  simp_rw [←mul_sum,effective_proxy_repeat_sum_label A L i j hij,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  let a := (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (⟨i,by omega⟩:Fin (L+1))
  let b := (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (⟨i+j,by omega⟩:Fin (L+1))
  let c := (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (Fin.last L)
  change (if a=b then A c u*_ else 0)=∑ v,A v u*(if a=b∧c=v then _ else 0)
  rw [sum_eq_single c]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · intro h
    exact (h (mem_univ _)).elim

#print axioms effective_proxy_static_repeat_closed_exact
end
end JSP960.TrueFourCycle
