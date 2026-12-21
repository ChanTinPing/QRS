module

public import Response.ER.Symmetric
@[expose] public section
open Finset Real Equiv Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C] [DecidableEq I]

def clash (a b : C × C) := if a.1 = b.1 ∨ a.2 = b.2 then (1:ℝ) else 0

def legalMass (p : Probe.Law (C × C)) (a : C × C) :=
  1 - (∑ j, p.w (a.1,j)) - (∑ i, p.w (i,a.2)) + p.w a

theorem legal_eq (p : Probe.Law (C × C)) (a : C × C) :
    avg p (fun b => 1 - clash a b) = legalMass p a := by
  have he (b : C × C) : p.w b * (1 - clash a b) =
      p.w b - (if a.1 = b.1 then p.w b else 0) -
      (if a.2 = b.2 then p.w b else 0) + (if a = b then p.w b else 0) := by
    simp only [clash,Prod.ext_iff]
    split_ifs <;> first | ring1 | tauto
  simp only [avg,he,sum_add_distrib,sum_sub_distrib,p.total,sum_ite_eq,mem_univ,ite_true]
  unfold legalMass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [sum_comm (f := fun i j => if a.1 = i then p.w (i,j) else 0)]
  simp

theorem legal_nn (p : Probe.Law (C × C)) (a : C × C) : 0 ≤ legalMass p a := by
  rw [← legal_eq]
  exact sum_nonneg fun b _ => mul_nonneg (p.nonneg b)
    (by simp only [clash]; split <;> norm_num)

def toll (p : Probe.Law (C × C)) (t : ℝ) (a : C × C) :=
  log (legalMass p a + exp (-t))

theorem cost_le (p : Probe.Law (C × C)) (t : ℝ) (a : C × C) :
    ∑ b, p.w b * exp (-t * clash a b) ≤ exp (toll p t a) := by
  rw [toll,exp_log (add_pos_of_nonneg_of_pos (legal_nn p a) (exp_pos _)),← legal_eq]
  conv_rhs => rhs; rw [← avg_const p (exp (-t))]
  rw [← Probe.add]
  apply Probe.mono
  intro b
  unfold clash
  split
  · simp
  simp [le_of_lt (exp_pos _)]

theorem clash_bound (p : Probe.Law (C × C)) (w : I × Bool → C × C)
    (ht : Typical (I × Bool) p (histogram w)) (r : ℝ) {t : ℝ} (ht' : 0 ≤ t) :
    shuffled w (budget clash r) ≤
      ((Fintype.card (I × Bool):ℝ)+1)^Fintype.card (C × C) *
        exp (Fintype.card I * avg p (toll p t) + t*r) :=
  budget_bound p w ht clash _ r ht' (by intro a b; simp only [clash,eq_comm]) (cost_le p t)
end Response.ER.Profile
