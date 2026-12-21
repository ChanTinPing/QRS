module

public import SATReverseStarMasks
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}


theorem weights_total (x : Fin n → UnitInterval) : ∑ i, Trial.weights x i = 1 := by
  unfold Trial.weights
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun k b => wt (x k) b)]
  refine Finset.prod_eq_one fun k _ => ?_
  simp [wt]

theorem c_partition (x : Fin 3 → UnitInterval) :
    Trial.partition id cMask x = 1 - (x 0).val*((x 1).val*(x 2).val) := by
  let t : Fin 3 → Bool := fun _ => true
  have he (i : Fin 3 → Bool) :
      cMask i * Trial.weights x (id i) =
        Trial.weights x i - (if i=t then Trial.weights x i else 0) := by
    have h : (∀ k,i k=true) ↔ i=t := funext_iff.symm
    simp only [cMask,h,id_eq]
    split <;> simp
  unfold Trial.partition
  simp_rw [he]
  rw [Finset.sum_sub_distrib,weights_total,Finset.sum_ite_eq']
  simp [Trial.weights,t,wt,Fin.prod_univ_succ]

def pairBits (m n : ℕ) : ((Fin n → Bool) × (Fin m → Bool)) ≃ (Fin (n+m) → Bool) where
  toFun z := Fin.addCases z.1 z.2
  invFun i := (fun k => i (Fin.castAdd m k),fun k => i (Fin.natAdd n k))
  left_inv z := by simp
  right_inv i := by ext k; exact Fin.addCases (fun l=>by simp) (fun l=>by simp) k

def noPulse (x : Fin n → UnitInterval) (i : Fin n → Bool) :=
  if i=(fun _ => false) then Trial.weights x i else 0

theorem noPulse_total (x : Fin n → UnitInterval) :
    ∑ i, noPulse x i = ∏ k, (1-(x k).val) := by
  unfold noPulse
  rw [Finset.sum_ite_eq']
  simp [Trial.weights,wt]

set_option maxHeartbeats 600000 in
theorem v_partition (m n : ℕ) (x : Fin (n+m)→UnitInterval) :
    Trial.partition id (vMask m n) x = SAT.W (∏ k : Fin m, (1-(x (Fin.natAdd n k)).val))
      (∏ k : Fin n, (1-(x (Fin.castAdd m k)).val)) := by
  let a := x ∘ Fin.castAdd m
  let b := x ∘ Fin.natAdd n
  have he (i : Fin n → Bool) (j : Fin m → Bool) :
      vMask m n (pairBits m n (i,j)) * Trial.weights x (id (pairBits m n (i,j))) =
        Trial.weights a i * noPulse b j + noPulse a i * Trial.weights b j -
          noPulse a i * noPulse b j := by
    have hi : (∀ k,i k=false) ↔ i=fun _ => false := funext_iff.symm
    have hj : (∀ k,j k=false) ↔ j=fun _ => false := funext_iff.symm
    simp only [vMask,noPulse,Trial.weights,id_eq,Fin.prod_univ_add (a:=n) (b:=m),
      pairBits,Equiv.coe_fn_mk,Fin.addCases_left,Fin.addCases_right,hi,hj,a,b,Function.comp_apply]
    by_cases ei : i = fun _=>false <;> by_cases ej : j = fun _=>false <;> simp [ei,ej]
  unfold Trial.partition
  rw [←Equiv.sum_comp (pairBits m n),Fintype.sum_prod_type]
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,weights_total,
    noPulse_total,←Finset.sum_mul,weights_total,noPulse_total]
  simp only [a,b,Function.comp_apply,SAT.W]
  ring

#print axioms v_partition
end Response.SATModel.ReverseReport.Cavity
