module

public import Response.ERLower.RareWitness
@[expose] public section

/-! Exact restriction of independent inputs to a per-slot predicate.
The conditional law is only used for a one-colour veto, never after a
global window is selected. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

def restriction (μ : Probe.Law X) (S : X → Prop) (h : 0 < probOf μ S) : Probe.Law X where
  w x := if S x then μ.w x / probOf μ S else 0
  nonneg x := by split; exact div_nonneg (μ.nonneg x) h.le; exact le_rfl
  total := by
    have e (x : X) : (if S x then μ.w x / probOf μ S else 0) =
        (if S x then μ.w x else 0)/probOf μ S := by split <;> simp_all
    simp_rw [e]
    rw [← sum_div]
    have e' : (∑ x,if S x then μ.w x else 0)=probOf μ S := by
      unfold probOf avg
      simp_rw [mul_ite,mul_one,mul_zero]
    rw [e',div_self h.ne']

theorem restriction_read (μ : Probe.Law X) (S : X → Prop) (h : 0 < probOf μ S) (f : X → ℝ) :
    avg (restriction μ S h) f = avg μ (fun x => if S x then f x else 0) / probOf μ S := by
  unfold avg restriction
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro x _
  by_cases hx : S x <;> simp [hx,div_mul_eq_mul_div]

theorem restriction_dependent (μ : Probe.Law X) (S : X → Prop) (h : 0 < probOf μ S)
    (f : (I → X) → ℝ) :
    avg (iid μ I) (fun a => if ∀ i,S (a i) then f a else 0) =
      (probOf μ S)^Fintype.card I * avg (iid (restriction μ S h) I) f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases ha : ∀ i,S (a i)
  · simp only [iid,restriction,ite_eq_left ha,ite_eq_left (ha _)]
    rw [prod_div_distrib,prod_const,card_univ]
    field_simp
  · push Not at ha
    obtain ⟨i,hi⟩ := ha
    have h0 : (iid (restriction μ S h) I).w a = 0 :=
      prod_eq_zero (mem_univ i) (by simp [restriction,hi])
    rw [h0,zero_mul,mul_zero]
    have h' : ¬ ∀ j,S (a j) := fun e => hi (e i)
    simp [h']

theorem avg_iid_coordinate (μ : Probe.Law X) (i : I) (f : X → ℝ) :
    avg (iid μ I) (fun a => f (a i)) = avg μ f := by
  rw [refresh μ i]
  simp only [Function.update_self,avg_const]

end Response.ERLower

#print axioms Response.ERLower.restriction_dependent
