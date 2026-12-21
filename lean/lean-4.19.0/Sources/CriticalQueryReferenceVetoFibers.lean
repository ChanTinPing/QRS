module

public import CriticalQueryResidualConditioning
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section

variable {α β γ : Type*} [Fintype α] [DecidableEq β] [DecidableEq γ]

theorem weighted_trace_sum_eq {p u v : α→ℝ} (f : α→β) (T : β→ℝ)
    (h : ∀ b,(∑ x∈univ.filter (fun x => f x=b),p x*u x)=
      ∑ x∈univ.filter (fun x => f x=b),p x*v x) :
    (∑ x,p x*u x*T (f x))=∑ x,p x*v x*T (f x) := by
  classical
  let S := (univ : Finset α).image f
  have hm : ∀ x∈(univ : Finset α),f x∈S := fun x hx => mem_image_of_mem f hx
  rw [←Finset.sum_fiberwise_of_maps_to hm,←Finset.sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro y hy
  have hConst (g : α→ℝ) :
    (∑ x∈univ.filter (fun x => f x=y),p x*g x*T (f x))=
      (∑ x∈univ.filter (fun x => f x=y),p x*g x)*T y := by
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [hConst,hConst,h]

theorem tilted_projected_eq_of_fibers (p : FiniteLaw α) (u v : α→ℝ) (f : α→β) (g : β→γ)
    (h : ∀ b,(∑ x∈univ.filter (fun x => f x=b),p.mass x*u x)=
      ∑ x∈univ.filter (fun x => f x=b),p.mass x*v x) :
    pushMass (g∘f) (tiltedMass p u)=pushMass (g∘f) (tiltedMass p v) := by
  classical
  have H : mean p u=mean p v := by
    simpa only [mean,mul_one] using weighted_trace_sum_eq (p:=p.mass) f (fun _ => 1) h
  funext z
  unfold pushMass tiltedMass
  rw [H]
  have hExpr (w : α→ℝ) :
    (∑ x,if (g∘f) x=z then p.mass x*w x/mean p v else 0) =
      (∑ x,p.mass x*w x*(if g (f x)=z then (1:ℝ) else 0))/mean p v := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro x _
    dsimp only [Function.comp_apply]
    by_cases hx : g (f x)=z <;> simp [hx]
  rw [hExpr,hExpr]
  exact congrArg (fun t => t/mean p v)
    (weighted_trace_sum_eq f (fun y => if g y=z then (1:ℝ) else 0) h)

end
end JSP960.CriticalQuery.Reference
