module

public import Response.ERLower.ConditionalMix
@[expose] public section

/-! Forgetting the priors of the other positions restores their iid
posterior marginal. The old and refreshed letters at the selected slot
remain coupled through that slot's own prior. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {D X : Type} [Fintype D] [Fintype X]

theorem avg_exchange (u : Probe.Law D) (v : Probe.Law X) (f : D → X → ℝ) :
    avg u (fun d => avg v (f d)) = avg v (fun x => avg u (fun d => f d x)) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  congr 1
  funext x
  congr 1
  funext d
  ring

/-- The output law of a conditionally generated letter with the prior forgotten. -/
def mixedLaw (u : Probe.Law D) (v : D → Probe.Law X) : Probe.Law X where
  w x := avg u (fun d => (v d).w x)
  nonneg x := Probe.nonneg _ (fun d => (v d).nonneg x)
  total := by
    rw [← avg_finite_sum]
    simp only [(v _).total,avg_const]

theorem avg_mixed (u : Probe.Law D) (v : D → Probe.Law X) (f : X → ℝ) :
    avg (mixedLaw u v) f = avg u (fun d => avg (v d) f) := by
  unfold avg
  change (∑ x,(∑ d,u.w d*(v d).w x)*f x) = ∑ d,u.w d*(∑ x,(v d).w x*f x)
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  congr 1
  funext d
  congr 1
  funext x
  ring

theorem iid_as_tensor {Y I : Type} [Fintype Y] [Fintype I] [DecidableEq I] (m : Probe.Law Y) :
    iid m I = tensor (fun _ : I => m) := by
  cases m
  rfl

theorem averaged_conditional_tensor (n : ℕ) (u : Probe.Law D) (v : D → Probe.Law X)
    (f : (Fin n → X) → ℝ) :
    avg (iid u (Fin n)) (fun d => avg (tensor (fun i => v (d i))) f) =
      avg (iid (mixedLaw u v) (Fin n)) f := by
  induction n with
  | zero =>
    let e (g : Fin 0 → D) : g = Fin.elim0 := funext fun i => Fin.elim0 i
    have h (d : Fin 0 → D) : d = Fin.elim0 := e d
    simp [iid_as_tensor,avg,tensor,Finset.univ_unique]
  | succ n ih =>
    rw [iid_as_tensor, tensor_cons,iid_as_tensor,tensor_cons,avg_mixed]
    apply congrArg (avg u)
    funext d
    simp_rw [tensor_cons]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [avg_exchange]
    apply congrArg (avg (v d))
    funext x
    rw [← iid_as_tensor,← iid_as_tensor]
    exact ih (fun xs => f (@Fin.cons n (fun _ => X) x xs))

end Response.ERLower

#print axioms Response.ERLower.averaged_conditional_tensor
