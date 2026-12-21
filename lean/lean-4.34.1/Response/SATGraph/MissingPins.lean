module

public import Response.SATGraph.ConditionBill
public import Response.SATGraph.Addresses
@[expose] public section

/-!
# A pin transcript after deletion of its nominated block

Only the answers to addresses in the omitted block can differ. The
addresses themselves remain observable. Their common permutation can
therefore be inverted before posterior disintegration.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {A Γ J X : Type} [Fintype A] {t : ℕ} {δ : ℝ}

theorem iid_switch (p q : Probe.Law A)
    (h : ∀ f : A → ℝ, (∀ x, |f x| ≤ 1) → |avg p f - avg q f| ≤ δ)
    (f : (Fin t → A) → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |avg (iid p _) f - avg (iid q _) f| ≤ t*δ := by
  induction t with
  | zero => simp [avg,iid]
  | succ t ih =>
    let g a := fun z : Fin t → A => f (Fin.cons (α:=fun _ => A) a z)
    rw [iid_cons,iid_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_sub_le _ (avg p fun x => avg (iid q _) (g x)) _).trans ?_
    exact add_le_add ((abs_avg_sub _ _ _).trans
      ((Probe.mono p (g:=fun _ => (t:ℝ)*δ) (fun x => ih (g x) (fun _ => hf _))).trans_eq
        (avg_const _ _))) (h _ (fun _ => abs_avg_bound _ (fun _ => hf _)))

namespace Slate
variable [Fintype Γ] [Nonempty Γ] [Fintype J] [Nonempty J] {n : ℕ}
    (loc : Fin n ↪ Γ) (next : Fin (n+1) ↪ Γ) (coh : ∀ j, loc j = next j.succ)
    (probe : J → X → Prop) (i : Fin (n+1)) (w : Fin (n+1) → X)

def moved (z : (Γ × J) × Bool) := (moveAddr (I:=J) next i z.1,z.2)

def answered (loc : Fin n ↪ Γ) (probe : J → X → Prop) (w : Fin n → X) (a : Γ × J) :=
  (a,check loc probe a w)

include coh in
theorem ask_shift (f : (Γ × J) × Bool → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    |avg (push (uniform _) (answered next probe w)) f -
      avg (push (uniform _) (moved next i ∘ answered loc probe (take i w))) f| ≤
      2/(Fintype.card Γ:ℝ) := by
  simp only [avg_push]
  conv_lhs => arg 1; rhs; rw [← rename_uniform (moveAddr (I:=J) next i).symm]
  refine (abs_avg_sub _ _ _).trans ?_
  have hbound := Probe.mono (uniform (Γ × J)) (f:=fun a =>
      |f (answered next probe w a) - f ((moved next i ∘ answered loc probe (take i w))
        ((moveAddr next i).symm a))|)
      (g:=fun a => if a.1 = next i then 2 else 0) (by
    intro a
    by_cases ha : a.1 = next i
    · rw [ite_eq_left ha]
      exact (abs_sub _ _).trans (le_trans (add_le_add (hf _) (hf _)) (by norm_num))
    · simp only [ha,ite_false,Function.comp_apply,moved,answered,
        Equiv.apply_symm_apply, check_old loc next coh probe i a w ha,sub_self,abs_zero,le_refl])
  refine hbound.trans (le_of_eq ?_)
  simp only [avg,uniform,Fintype.sum_prod_type,Fintype.card_prod,← mul_sum]
  rw [sum_comm]
  simp
  have hg : (Fintype.card Γ:ℝ) ≠ 0 := by positivity
  have hj : (Fintype.card J:ℝ) ≠ 0 := by positivity
  field_simp

include coh in
theorem pins_shift (f : Window.Transcript (Γ × J) t → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    |avg (iid (uniform _) (Fin t)) (fun v => f (replies (fun a => check next probe a w) v)) -
      avg (iid (uniform _) (Fin t)) (fun v =>
        f (moved next i ∘ replies (fun a => check loc probe a (take i w)) v))| ≤
      t*(2/(Fintype.card Γ:ℝ)) := by
  have h := iid_switch _ _ (ask_shift loc next coh probe i w) f hf
  rw [← push_iid,← push_iid,avg_push,avg_push] at h
  exact h

end Slate

end Response.SATGraph
