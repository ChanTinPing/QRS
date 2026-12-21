module

public import CriticalQueryPredictableHellinger
@[expose] public section

/-!
# Hellinger data processing for terminal query projections
Grouping membership bits into offspring/mark counts cannot increase the
conditional Hellinger budget; this can be applied before adaptive stopping.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

def mapLaw (p : FiniteLaw α) (f : α → β) : FiniteLaw β where
  mass := pushMass f p.mass
  nonneg _ := sum_nonneg fun x _ => by split; exact p.nonneg x; exact le_rfl
  total := by
    unfold pushMass
    rw [sum_comm]
    simp [p.total,eq_comm]

theorem affinity_mapLaw (p q : FiniteLaw α) (f : α → β) :
    aff p q ≤ aff (mapLaw p f) (mapLaw q f) := by
  classical
  have hsum : aff p q = ∑ y : β, ∑ x ∈ univ.filter (fun x => f x = y),
      √(p.mass x) * √(q.mass x) := by
    rw [aff]
    simp only [sum_filter]
    rw [sum_comm]
    simp [eq_comm]
  rw [hsum,aff]
  apply sum_le_sum
  intro y _
  have h := Real.sum_sqrt_mul_sqrt_le (univ.filter (fun x => f x = y)) p.nonneg q.nonneg
  simpa only [mapLaw,pushMass,sum_filter] using h

theorem hsq_mapLaw (p q : FiniteLaw α) (f : α → β) :
    hsq (mapLaw p f) (mapLaw q f) ≤ hsq p q := by
  rw [hsq_aff,hsq_aff]
  linarith [affinity_mapLaw p q f]

omit [Fintype β] [DecidableEq β] in
theorem hsq_triangle_sq (p q r : FiniteLaw α) :
    hsq p r ≤ 2*(hsq p q+hsq q r) := by
  let h (x : α) := √(p.mass x) - √(q.mass x)
  let g (x : α) := √(q.mass x) - √(r.mass x)
  have hp (x : α) :
      (√(p.mass x) - √(r.mass x))^2 ≤ 2*((h x)^2+(g x)^2) := by
    have hh := sq_nonneg (h x - g x)
    dsimp [h,g] at hh ⊢
    nlinarith
  have hs := sum_le_sum (s := (univ : Finset α)) (fun x _ => hp x)
  simpa only [hsq,h,g,← mul_sum,sum_add_distrib] using hs

#print axioms hsq_mapLaw
#print axioms hsq_triangle_sq
end
end JSP960.CriticalQuery.Predictable

