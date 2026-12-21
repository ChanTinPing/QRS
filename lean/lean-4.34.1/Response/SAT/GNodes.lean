module

public import Response.SAT.GRange
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open SATModel.Field (Alive Box Rates arm_warning)
open SATModel.Field.Mesh (uniform_arm verified_accurate)
open Horner (rootNode root_step root_pos root_le_one)
variable {r D d k : ℝ} {P : Law} {j : ℕ}

theorem arm_aux (hd : d ∈ Rates) (hp : P ∈ Box) :
    Alive (armPrior d P) ∧ SATModel.moment (armPrior d P) 1 ≤ 0.31 := by
  obtain ⟨ha,hm,_⟩ := uniform_arm verified_accurate hd hp
  rw [arm_warning] at ha hm
  exact ⟨ha,hm⟩

theorem one_g : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num

theorem near_price (hd : d ∈ Rates) (hp : P ∈ Box)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1) (i : Bool) :
    priceZ (armPrior d P) i r D ≤ priceZ mini i r D + budgetZ i * 0.0000302 :=
  sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (price_proxy hr hD hd hp mini_alive mini_near i))

theorem base_node (h : GridTable) (hd : d ∈ Rates) (hp : P ∈ Box) (hj : j ≤ 73) :
    priceZ (armPrior d P) false 1 (gnode j) ≤ unscaled Diag.single j + 17*0.0000302 :=
  (near_price hd hp one_g (node_mem j) false).trans (add_le_add_left (h.base j hj) _)

theorem pair_node (h : GridTable) (hd : d ∈ Rates) (hp : P ∈ Box)
    (he : SAT.scalar d P = P) (hj : j ≤ 73) :
    ∀ r ∈ Set.Ioc (0:ℝ) 1, priceZ (armPrior d P) true r (gnode j) +
    priceZ (armPrior d P) false 1 (r*gnode j) ≤
    unscaled Diag.summed j + 110*(0.0000302+0.0000187484375) := by
  obtain ⟨ha,hm⟩ := arm_aux hd hp
  rw [mul_add,←add_assoc]
  apply segment_bound
  · linarith only [(unscaled_floor hj).1]
  · norm_num
  · intro r hr hs
    linarith only [tiny_left ha hm hr (node_mem j) hs (node_mono hj) true,
      tiny_right ha hm hr (node_mem j) hs false]
  · intro i hi
    rw [node_prod]
    have hl := near_price hd hp (node_mem i) (node_mem j) true
    have hr := near_price hd hp one_g (node_mem (i+j)) false
    simp only [budgetZ,ite_true,Bool.false_eq_true,ite_false] at hl hr
    unfold unscaled
    linarith only [hl,hr,h.pair j hj i hi]
  intro r _ i hc
  have hl := (abs_le.mp (hc.cost_left (root_le_one i) hd hp he (node_mem j) true)).2
  have hr := (abs_le.mp (hc.cost_right (root_le_one i) hd hp he one_g (node_mem j) false)).2
  simp only [budgetZ,ite_true,Bool.false_eq_true,ite_false] at hl hr
  rw [mul_comm (gnode j) r,mul_comm (gnode j) (_^2),mul_comm (gnode j) (_^2)] at hr
  unfold interpolate gnode at *
  linarith only [hl,hr]

theorem double_node (h : GridTable) (hd : d ∈ Rates) (hp : P ∈ Box)
    (he : SAT.scalar d P = P) (hj : j ≤ 73)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (hk : k ∈ Set.Ioc (0:ℝ) 1) :
    priceZ (armPrior d P) true r (k*gnode j) ≤
    unscaled Diag.double j + 93*(0.0000302+0.0000187484375) := by
  obtain ⟨ha,hm⟩ := arm_aux hd hp
  rw [mul_add,←add_assoc]
  apply radial_end ha hr hk (node_mem j)
  · apply segment_bound
    · linarith only [(unscaled_floor hj).2]
    · norm_num
    · intro w hw hs
      linarith only [tiny_left ha hm hw (node_mem j) hs (node_mono hj) true]
    · intro i hi
      exact (near_price hd hp (node_mem i) (node_mem j) true).trans
        (add_le_add_left (h.front j hj i hi) _)
    intro w _ i hc
    exact sub_le_iff_le_add'.mp
      (abs_le.mp (hc.cost_left (root_le_one i) hd hp he (node_mem j) true)).2
  apply segment_bound
  · linarith only [(unscaled_floor hj).2]
  · norm_num
  · intro w hw hs
    linarith only [tiny_right ha hm hw (node_mem j) hs true]
  · intro i hi
    rw [node_prod]
    exact (near_price hd hp one_g (node_mem (i+j)) true).trans
      (add_le_add_left (h.rim j hj i hi) _)
  intro w _ i hc
  have hh := (abs_le.mp (hc.cost_right (root_le_one i) hd hp he one_g (node_mem j) true)).2
  rw [mul_comm (gnode j) w,mul_comm (gnode j) (_^2),mul_comm (gnode j) (_^2)] at hh
  exact sub_le_iff_le_add'.mp hh

end Response.SAT.Frame
#print axioms Response.SAT.Frame.base_node
#print axioms Response.SAT.Frame.pair_node
#print axioms Response.SAT.Frame.double_node
