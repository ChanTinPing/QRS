module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Response.ER.ProbeLaw
@[expose] public section

/-! A nonbacktracking marked path is a counting object, not a
probability transition with row mass one. Reversal is exact before
estimating a forward or reverse conditional error. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical
noncomputable section
namespace Response.ERLower

variable {A I W : Type} [Fintype I] [Fintype W]

def incidences (q : Probe.Law W) (active : W → I → Prop) (tag : W → I → A) (s t : A) : ℝ :=
  avg q (fun w => ∑ i,∑ j,
    if i≠j ∧ active w i ∧ active w j ∧ tag w i=s ∧ tag w j=t then 1 else 0)

theorem incidences_symm (q : Probe.Law W) (active : W → I → Prop) (tag : W → I → A)
    (s t : A) : incidences q active tag s t=incidences q active tag t s := by
  unfold incidences
  apply congrArg (avg q)
  funext w
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl fun i _ => ?_)
  congr 1
  exact propext ⟨fun h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩,
    fun h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩⟩

def twistedStep (rev : A → A) (p : A → ℝ) (C : A → A → ℝ) (s t : A) :=
  C (rev s) t / p s

theorem twistedStep_balance (rev : A → A) (p : A → ℝ) (C : A → A → ℝ)
    (hr : Function.Involutive rev) (hp : ∀ x,p x≠0) (hC : ∀ s t,C s t=C t s) (s t : A) :
    p s*twistedStep rev p C s t=p (rev t)*twistedStep rev p C (rev t) (rev s) := by
  unfold twistedStep
  rw [← mul_div_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ (hp s),
    mul_div_cancel_left₀ _ (hp (rev t)),hr,hC]

def pathWeight (K : A → A → ℝ) (x : A) (interior : List A) (z : A) : ℝ :=
  match interior with
  | [] => K x z
  | y::ys => K x y*pathWeight K y ys z

theorem pathWeight_append (K : A → A → ℝ) (x : A) (l : List A) (y z : A) :
    pathWeight K x (l++[y]) z=pathWeight K x l y*K y z := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih => simp [pathWeight,List.cons_append,ih,mul_assoc]

/-- The initial symbol mass charges the complete rooted path once.
No reversibility of the conditional distribution of letters without
its initial symbol mass is claimed. -/
theorem reverse_weighted_path (rev : A → A) (p : A → ℝ) (K : A → A → ℝ)
    (hp : ∀ a,p (rev a)=p a)
    (hK : ∀ s t,p s*K s t=p (rev t)*K (rev t) (rev s))
    (l : List A) (x z : A) :
    p x*pathWeight K x l z=p (rev z)*pathWeight K (rev z) (l.reverse.map rev) (rev x) := by
  induction l generalizing x with
  | nil => exact hK x z
  | cons y l ih =>
    rw [List.reverse_cons,List.map_append,List.map_singleton,pathWeight,pathWeight_append]
    calc
      _ = (p x*K x y)*pathWeight K y l z := by ring
      _ = (p y*pathWeight K y l z)*K (rev y) (rev x) := by rw [hK x y,hp y]; ring
      _ = _ := by rw [ih];ring

theorem reverse_actual_star_path (q : Probe.Law W) (active : W → I → Prop) (tag : W → I → A)
    (rev : A → A) (p : A → ℝ) (hr : Function.Involutive rev)
    (hp : ∀ a,p a≠0) (hs : ∀ a,p (rev a)=p a)
    (l : List A) (x z : A) :
    let K := twistedStep rev p (incidences q active tag)
    p x*pathWeight K x l z=p (rev z)*pathWeight K (rev z) (l.reverse.map rev) (rev x) :=
  reverse_weighted_path rev p _ hs (twistedStep_balance rev p _ hr hp (incidences_symm q active tag)) l x z

variable [Fintype A]

def rowPower (K : A → A → ℝ) (f : A → ℝ) : ℕ → A → ℝ
  | 0 => f
  | n+1 => fun a => ∑ b,K a b*rowPower K f n b

/-- A path envelope need only contract a weighted row test. The total
unweighted row mass of the counting kernel may greatly exceed one. -/
theorem rowPower_bound (K : A → A → ℝ) (weight f : A → ℝ) {ρ : ℝ}
    (hK : ∀ a b,0≤K a b) (hρ : 0≤ρ)
    (hW : ∀ a,(∑ b,K a b*weight b)≤ρ*weight a) (hf : ∀ a,f a≤weight a)
    (n : ℕ) (a : A) : rowPower K f n a≤ρ^n*weight a := by
  induction n generalizing a with
  | zero => simpa [rowPower] using hf a
  | succ n ih =>
    unfold rowPower
    have h := sum_le_sum (s:=univ) (fun b _ => mul_le_mul_of_nonneg_left (ih b) (hK a b))
    apply h.trans
    simp_rw [mul_left_comm (K a _) (ρ^n),← mul_sum,pow_succ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hW a) (pow_nonneg hρ _)

end Response.ERLower

#print axioms Response.ERLower.reverse_actual_star_path
#print axioms Response.ERLower.rowPower_bound
