module

public import ERFullRecord
@[expose] public section

/-! A changed transcript entry toggles at most two bits. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

open Response.Observation

private theorem flip_charge {X : Type} [Fintype X] [DecidableEq X] (x y : X) {c : ℝ} (hc : 0 ≤ c) :
    (∑ a, Observation.charge c (decide (x=a)) (decide (y=a))) ≤
      @ite ℝ (x=y) (Classical.propDecidable _) 0 (2*c) := by
  by_cases same : x = y
  · simp [same,Observation.charge]
  rw [ite_eq_right same]
  refine le_trans (b:=∑ a, ((if x=a then c else 0) + (if y=a then c else 0)))
    (sum_le_sum fun a _ => ?_) ?_
  · by_cases hx : x=a <;> by_cases hy : y=a <;>
      simp [Observation.charge,hx,hy,hc]
  rw [sum_add_distrib]
  simp [two_mul]

variable {l n t : ℕ} {A : Type} [Fintype A] {c : ℝ} {F : FullLog l A n t → ℝ}

theorem pins_short (hc : 0 ≤ c) (hf : IsShort fullCode c F) (z : Fin n → Z l)
    (g : Graph (Slots (n*B l))) (u v : Window.Transcript (Slots (n*B l) × A) t) :
    F ((z,some u),g) ≤ F ((z,some v),g) + recordCost (2*c) u v := by
  refine (hf _ _).trans (add_le_add le_rfl ?_)
  have nil (b : Bool) : Observation.charge c b b = 0 := by simp [Observation.charge]
  unfold distance recordCost
  simp only [Fintype.sum_sum_type,Fintype.sum_option,fullCode,Option.map_some,nil,
    sum_const_zero,zero_add,Option.isSome_some,Option.some.injEq]
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun i _ => flip_charge (u i) (v i) hc)

theorem move_short {S T : Type} [Fintype S] [Fintype T] (e : S ≃ T)
    {G : Graph T → ℝ} (hg : ShortGraph c G) :
    ShortGraph c (fun g => G (moveGraph e g)) := by
  intro g h
  refine (hg _ _).trans (add_le_add le_rfl (le_of_eq ?_))
  unfold distance
  rw [← Equiv.sum_comp (Equiv.prodCongr e e)]
  simp [moveGraph]

end Response.ERLower.Macro
