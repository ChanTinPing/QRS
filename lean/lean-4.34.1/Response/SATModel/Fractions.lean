module

public import Response.SATModel.GridScreen
@[expose] public section

/-!
# A real, two-pole formula for a row of the envelope

The transformation of the second probe is a = 1/(2-y), b = 1-a.
The denominators against a first probe x are only 1-xa, 1-xb and
1-x/2. This avoids rearranging two infinite series.
-/

noncomputable section
namespace Response.SATModel.Field.Poles
open Real Finset
open scoped RealInnerProductSpace

def hot (y : ℝ) := 1 / (2-y)
def cold (y : ℝ) := 1 - hot y
def lit (p : Probe) := 1-p.val.val

variable {p : Probe} {x y : ℝ}

theorem live (p : Probe) : lit p ∈ Set.Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr p.val.property.2,sub_lt_self 1 p.property⟩

theorem hot_mem (hy : y ∈ Set.Ico (0:ℝ) 1) : hot y ∈ Set.Icc (0:ℝ) 1 := by
  have hh : 1 < 2-y := by linarith only [hy.2]
  rw [hot,Set.mem_Icc,div_le_iff₀ (by linarith)]
  exact ⟨div_nonneg zero_le_one (by linarith),by linarith⟩

theorem cold_mem (hy : y ∈ Set.Ico (0:ℝ) 1) : cold y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (hot_mem hy).2,sub_le_self _ (hot_mem hy).1⟩

theorem hit_mem (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x*y ∈ Set.Ico (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans_lt hx.2⟩

theorem probe_ratio (p : Probe) : ratio p.val = 2*hot (lit p)-1 := by
  have h := p.property
  unfold ratio hot lit
  rw [show 2-(1-p.val.val)=1+p.val.val by ring]
  field_simp
  ring

theorem probe_point (hx : 0 < x) (hx' : x < 1) :
    ratio (point x hx hx').val = x/(2-x) := by
  simp [ratio,point,show 1+(1-x)=2-x by ring]

theorem lit_point (hx : 0 < x) (hx' : x < 1) : lit (point x hx hx') = x := by
  simp [lit,point]

theorem factor (hx : 0 < x) (hx' : x < 1) (p : Probe) :
    1 - ratio (point x hx hx').val ^ 2 * ratio p.val ^ 2 =
      (1-x*hot (lit p))*(1-x*cold (lit p)) / (1-x*0.5)^2 := by
  rw [probe_point,probe_ratio p,cold]
  have hd : 0 < 1-x*0.5 := by linarith
  rw [show 2-x=2*(1-x*0.5) by ring]
  field_simp
  ring

theorem log_form (hx : 0 < x) (hx' : x < 1) (p : Probe) :
    evenCost (point x hx hx').val p.val =
      -log (1-x*hot (lit p)) + -log (1-x*cold (lit p)) - 2*(-log (1-x*0.5)) := by
  have ht : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.le,hx'⟩
  have a := sub_pos.mpr (hit_mem ht (hot_mem (live p))).2
  have b := sub_pos.mpr (hit_mem ht (cold_mem (live p))).2
  have c : 0 < 1-x*0.5 := by linarith
  rw [evenCost,factor,log_div (mul_pos a b).ne' (pow_ne_zero _ c.ne'),log_mul a.ne' b.ne',log_pow]
  norm_num
  ring

theorem linear_form (hx : 0 < x) (hx' : x < 1) (p : Probe) :
    linearCost (point x hx hx').val p.val =
      x*0.5/(1-x*0.5) - x*(cold (lit p))^2/(1-x*hot (lit p)) -
        x*hot (lit p)*cold (lit p)/(1-x*cold (lit p)) := by
  have ht : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.le,hx'⟩
  have a := sub_pos.mpr (hit_mem ht (hot_mem (live p))).2
  have b := sub_pos.mpr (hit_mem ht (cold_mem (live p))).2
  have c : 0 < 1-x*0.5 := by linarith
  rw [linearCost,factor,probe_point,probe_ratio p,show 2-x=2*(1-x*0.5) by ring]
  field_simp
  unfold cold
  ring

#print axioms log_form
#print axioms linear_form
end Response.SATModel.Field.Poles
