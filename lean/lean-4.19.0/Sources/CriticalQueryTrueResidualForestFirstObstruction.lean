module

public import CriticalQueryTrueResidualForestInducedBudget
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
universe u
variable {X : Type u} [DecidableEq X] [Fintype X]

theorem forest_first_bad_event_exact (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (S : Finset X) (law : FiniteLaw X)
    (hS : 0<(forestLabelings H G (.cons c s) p).card)
    (hLaw : ∀ x,law.mass x=(((forestLabelings H G (.cons c s) p).filter
      (fun a=>forestLabelRoot a=x)).card:ℝ)/((forestLabelings H G (.cons c s) p).card:ℝ)) :
    forestFirstBadCount H G c s p S =
      eventProb law (forestLocalObstruction G p S)*((forestLabelings H G (.cons c s) p).card:ℝ) := by
  classical
  let Z := forestLabelings H G (.cons c s) p
  let F := univ.filter (forestLocalObstruction G p S)
  have hz : 0<(Z.card:ℝ) := by exact_mod_cast hS
  have he := sum_card_fiberwise_eq_card_filter Z F (forestLabelRoot (c:=c) (s:=s))
  have hFilter : Z.filter (fun a=>forestLabelRoot a∈F) =
      Z.filter (fun a=>forestLocalObstruction G p S (forestLabelRoot a)) := by
    ext a
    simp [F]
  rw [hFilter] at he
  unfold forestFirstBadCount eventProb
  rw [←sum_filter]
  change (((Z.filter (fun a=>forestLocalObstruction G p S (forestLabelRoot a))).card:ℝ)) =
    (∑ x ∈ F,law.mass x)*(Z.card:ℝ)
  rw [sum_mul,←he,Nat.cast_sum]
  apply sum_congr rfl
  intro x hx
  rw [hLaw x]
  change _ = _ / (Z.card:ℝ) * (Z.card:ℝ)
  exact (div_mul_cancel₀ _ hz.ne').symm

omit [DecidableEq X] [Fintype X] in
theorem forest_allowed_some_card (H : Finset X) (G : SimpleGraph X) (x : X) :
    ((forestAllowed H G (some x)).card:ℝ) = forestHostDegree H (forestAdjMatrix G) x := by
  classical
  unfold forestAllowed forestHostDegree forestAdjMatrix
  change (((H.filter (fun y=>G.Adj x y)).card:ℝ)) = ∑ y ∈ H,if G.Adj x y then 1 else 0
  rw [←sum_filter]
  simp

end
end JSP960.CriticalQuery.FixedSample
