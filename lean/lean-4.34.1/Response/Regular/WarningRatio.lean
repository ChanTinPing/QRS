module

public import Response.Regular.Pairings
public import Mathlib.Tactic.Ring
@[expose] public section

open Equiv
noncomputable section
namespace Response.Regular

variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

def opposite (rev : A → A) (p : A → ℝ) (a b : A) :=
  if rev a = b then p a else 0

def compatible (rev : A → A) (w : E × Bool → A) : ℝ :=
  edgeWeight (fun a b => if rev a = b then 1 else 0) w

omit [Fintype A] [DecidableEq E] in
theorem indicator (rev : A → A) (w : E × Bool → A) :
    compatible rev w = if ∀ e, rev (w (e,false)) = w (e,true) then 1 else 0 := by
  unfold compatible edgeWeight
  split
  · rename_i h
    exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
  · rename_i h
    push Not at h
    obtain ⟨e,he⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [he]

omit [Fintype A] [DecidableEq E] in
/-- Each reverse pair carries one factor q. No logarithms or asymptotic
approximations are used in this cancellation. -/
theorem edge_cancel (rev : A → A) (hr : Function.Involutive rev)
    (p θ : A → ℝ) (hp : ∀ a, 0 < p a) (q : ℝ)
    (rel : ∀ a, θ a * θ (rev a) = q * p a) (v : E × Bool → A) :
    iidWeight θ v * edgeWeight (fun a b => opposite rev p a b / (p a*p b)) v =
      q ^ Fintype.card E * compatible rev v := by
  unfold iidWeight compatible edgeWeight
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  simp only [Fintype.prod_bool,opposite]
  by_cases h : rev (v (e,false)) = v (e,true)
  · rw [ite_eq_left h, ite_eq_left h, ← h]
    have t := rel (rev (v (e,false)))
    rw [hr] at t
    have h₁ := hp (v (e,false))
    have h₂ := hp (rev (v (e,false)))
    field_simp
    linarith
  · simp [h]

/-- Warning I (5) for any finite family of ordered stars. A restriction on
the stars is encoded by choosing the family itself. -/
theorem warning_ratio {X : Type*} [Fintype X]
    (rev : A → A) (hr : Function.Involutive rev)
    (p θ : A → ℝ) (hp : ∀ a, 0 < p a) (q : ℝ)
    (rel : ∀ a, θ a * θ (rev a) = q * p a) (label : X → E × Bool → A) :
    q ^ Fintype.card E *
      ((∑ σ : Perm (E × Bool), ∑ x, compatible rev (label x ∘ σ)) /
        (Fintype.card (Perm (E × Bool)) : ℝ)) =
    ∑ x, iidWeight θ (label x) *
      (weightedCount (edgeWeight (E:=E) (opposite rev p)) (histogram (label x)) /
      weightedCount (iidWeight (E:=E) p) (histogram (label x))) := by
  rw [Finset.sum_comm,div_eq_mul_inv,← mul_assoc,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← port_ratio p hp (opposite rev p) (label x),div_eq_mul_inv,← mul_assoc]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have inv : iidWeight θ (label x ∘ σ) = iidWeight θ (label x) :=
    Equiv.prod_comp σ (fun i => θ (label x i))
  rw [← inv, edge_cancel rev hr p θ hp q rel]

end Response.Regular
