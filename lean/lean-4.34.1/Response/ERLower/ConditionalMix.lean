module

public import Response.ERLower.Calibration
@[expose] public section

/-! Averaging over independently chosen priors before conditional
resampling exposes one joint head pair and an independent exterior.
This statement concerns the tree's independent prior experiment. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {D X I : Type} [Fintype D] [Fintype X] [Fintype I] [DecidableEq I] {k : ℕ}

def disintegration (q : Probe.Law D) (m : D → Probe.Law X) : Probe.Law (D × X) where
  w z := q.w z.1 * (m z.1).w z.2
  nonneg z := mul_nonneg (q.nonneg _) ((m _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum]
    simp [(m _).total,q.total]

def productCoordinates : ((I → D) × (I → X)) ≃ (I → D × X) where
  toFun z i := (z.1 i,z.2 i)
  invFun a := ((fun i => (a i).1),(fun i => (a i).2))
  left_inv _ := rfl
  right_inv a := by funext i; exact Prod.eta (a i)

theorem conditional_tensor (q : I → Probe.Law D) (m : (i : I) → D → Probe.Law X)
    (f : (I → D × X) → ℝ) :
    avg (tensor (fun i => disintegration (q i) (m i))) f =
      avg (tensor q) (fun d => avg (tensor (fun i => m i (d i))) (fun x => f (fun i => (d i,x i)))) := by
  unfold avg
  rw [← Equiv.sum_comp productCoordinates,Fintype.sum_prod_type]
  simp only [mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro x _
  change (∏ i,(q i).w (d i)*(m i (d i)).w (x i))*f (fun i => (d i,x i)) =
    (∏ i,(q i).w (d i))*((∏ i,(m i (d i)).w (x i))*f (fun i => (d i,x i)))
  rw [prod_mul_distrib,mul_assoc]

theorem variance_pair_twice (μ : Probe.Law X) (f : X → ℝ) :
    avg μ (fun x => avg μ (fun y => (f x-f y)^2)) =
      2 * avg μ (fun x => (f x-avg μ f)^2) := by
  have h (x y : X) : (f x-f y)^2 = (f x)^2 - (2*f x)*f y+(f y)^2 := by ring
  have hη (x : X) : avg μ (fun y => (f x-f y)^2) =
      (f x)^2-(2*f x)*avg μ f + avg μ (fun y => (f y)^2) := by
    simp_rw [h]
    rw [Probe.add,avg_sub,avg_const,Probe.scale]
  have g (x : X) : (f x-avg μ f)^2 = (f x)^2-(2*avg μ f)*f x+(avg μ f)^2 := by ring
  have e (x : X) : (2*f x)*avg μ f = (2*avg μ f)*f x := by ring
  simp_rw [hη,g,e]
  rw [Probe.add,avg_sub,Probe.scale,avg_const,Probe.add,avg_sub,Probe.scale,avg_const]
  ring

theorem same_prior_cost (μ : Probe.Law X) (p : X → Letter k) :
    avg μ (fun x => avg μ (fun y => normChange (p x) (p y))) =
      2 * avg μ (fun x => normChange (p x) (meanLetter μ p)) := by
  unfold normChange
  simp only [avg_finite_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  exact variance_pair_twice μ (fun x => (p x).p a)

end Response.ERLower

#print axioms Response.ERLower.conditional_tensor
#print axioms Response.ERLower.same_prior_cost
