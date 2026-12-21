module

public import Response.SATModel.UniformArm
public import Response.SATModel.RootBlocks
public import Response.SATModel.RootTile
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

set_option maxHeartbeats 650000

theorem hit_late {n : ℕ} (h : ticks n+3 ≤ 400000000) (hn : n ≤ 12000) :
    hit trial n ≤ 0.000000000004 := by
  have h₁ : (ticks n:ℝ)+3 ≤ 400000000 := by exact_mod_cast h
  linarith only [(tick_below n hn).cost,h₁]

theorem late_rad (i : ℕ) :
    rad trial (i+12000)^3 / (((i+12000:ℕ):ℝ)+1) ≤
      (0.000000000004*0.000002/12000)*(0.999994:ℝ)^i := by
  have ht : rad trial (i+12000)^2 ≤ 0.000000000004*(0.999994:ℝ)^i := by
    rw [rad_sq trial_alive,←hit_coord trial_alive,show i+12000+1=12000+(i+1) by omega]
    apply (trial_late 12000 (i+1)).trans
    exact mul_le_mul (hit_late last_tick le_rfl)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity) (by norm_num)
  have hr : 0 ≤ rad trial (i+12000) := Real.sqrt_nonneg _
  have hu : rad trial (i+12000) ≤ 0.000002 := by
    apply le_of_sq_le_sq _ (by norm_num)
    exact ht.trans ((mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num))
  rw [pow_succ]
  have hd : (12000:ℝ) ≤ ((i+12000:ℕ):ℝ)+1 := by push_cast; linarith
  refine (div_le_div₀ (by positivity) (mul_le_mul ht hu hr (by positivity))
    (by norm_num : (0:ℝ)<12000) hd).trans_eq ?_
  ring

theorem short_harmonic (n : ℕ) (hn : n ≤ 2^14) :
    ∑ j ∈ range n, (1:ℝ)/((j:ℝ)+1) ≤ 15 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hn) (by intros; positivity))
  exact (harmonic 14).trans (by norm_num)

def cubicLower : ℝ := (cubicInteger:ℝ)/10^40

theorem assemble_box {x y z a : ℝ} (h : x ≤ y ∧ y ≤ x+0.00000000000000000008*a)
    (hp : 0 ≤ z-y) (hu : z-y ≤ 0.000000000004*0.000002/12000*(1-0.999994)⁻¹)
    (ha : a ≤ 15) : x ≤ z ∧ z ≤ x+0.000000000000000114 :=
  ⟨by linarith only [h.1,hp], by linarith only [h.2,ha,hu]⟩

theorem cubic_box :
    cubicLower ≤ rootPrice trial ∧ rootPrice trial ≤ cubicLower + 0.000000000000000114 := by
  have h := accumulated 12000 le_rfl
  rw [exact_cubic] at h
  have hx := (hasSum_nat_add_iff' 12000).mpr (root_sum trial_alive)
  have hu := hasSum_le late_rad hx
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.999994) (by norm_num)).mul_left
      (0.000000000004*0.000002/12000))
  have hp := hasSum_le (fun j => by unfold rad; positivity) (show HasSum (fun _ : ℕ => (0:ℝ)) 0 from hasSum_zero) hx
  exact assemble_box h hp hu (short_harmonic 12000 (by decide))

#print axioms cubic_box
end Response.SATModel.Field.Mesh
