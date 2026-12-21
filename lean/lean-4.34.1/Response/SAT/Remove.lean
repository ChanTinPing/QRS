module

public import Response.SAT.Side
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (Law UnitInterval)
variable {A B C D : ChannelLaw} {ρ σ : Law}

def marginal (μ ν : Measure State) := ∫ p : State × State, side p.1 p.2 ∂μ.prod ν

theorem decompose (x y : State) :
    expanded x y = field x y + side x y + side y x := by
  have he : prior y x = prior x y := by unfold prior total; ring
  rw [expanded,field,side,side,he]
  have h (a b c d : ℝ) : total c d a b = total a b c d := by unfold total; ring
  simp only [core,row,base,post,h x.1.2.val x.2.2.val]
  ring

theorem split_bill (ha : SafeArm A) (hb : SafeArm B) (hc : SafeArm C) (hd : SafeArm D) :
    seriesFee (merge A D) (merge B C) =
      energy (coupled A B) (coupled C D) + marginal (coupled A B) (coupled C D)
        + marginal (coupled C D) (coupled A B) := by
  have he := finite_energy (sound ha hb) (sound hc hd)
  have hl := side_int (sound ha hb) (sound hc hd)
  have hr := side_int (sound hc hd) (sound ha hb)
  rw [← merged_bill]
  simp only [decompose]
  have hi : Integrable (fun p : State × State => field p.1 p.2 + side p.1 p.2)
      ((coupled A B).prod (coupled C D)) := he.add hl
  have hj : Integrable (fun p : State × State => side p.2 p.1)
      ((coupled A B).prod (coupled C D)) := hr.swap
  rw [integral_add hi hj,integral_add he hl]
  exact congrArg (fun z => energy (coupled A B) (coupled C D) +
    marginal (coupled A B) (coupled C D) + z)
    (integral_prod_swap (μ := coupled C D) (ν := coupled A B)
      (fun p : State × State => side p.1 p.2))

def charge (x : State) (p : Input) := 4 / total x.1.1.val x.2.1.val p.1.val p.2.val

theorem projected (ha : Calibrated ρ A) (hb : Calibrated σ B) (hs : Sound (coupled A B))
    (x : State) (hx : good x) (hi : Integrable (side x) (coupled A B)) :
    (∫ y, side x y ∂coupled A B) =
      (∫ y, applyVal (shift x) y * (2 * charge x y) ∂independent ρ σ)
      - (∫ y, charge x y ∂independent ρ σ) := by
  have hm : Measurable (charge x) := by unfold charge total; fun_prop
  have hv : Integrable (fun y => charge x (before y)) (coupled A B) := by
    refine (hs.right.const_mul (4*x.1.1.val⁻¹)).mono'
      (hm.comp (show Measurable before by unfold before; fun_prop)).aestronglyMeasurable ?_
    filter_upwards [hs.live] with y hy
    have hp := mul_pos hx.1 hy.2
    have h := lower_prior x y
    change ‖4 / prior x y‖ ≤ _
    rw [norm_eq_abs,abs_of_nonneg (div_nonneg (by norm_num) (hp.trans_le h).le)]
    apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) hp h).trans
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  let k := fun _ _ : UnitInterval => fullValue
  have hk : Continuous (Function.uncurry k) := continuous_const
  have hf : AffinePair k :=
    ⟨fun _ => ⟨1,0,fun _ => by simp [k,fullValue]⟩,
     fun _ => ⟨1,0,fun _ => by simp [k,fullValue]⟩⟩
  have h0 := projection ha hb hk hf hm
  have ho (p : Input) : applyVal k p = 1 := rfl
  simp only [ho,one_mul] at h0
  rw [← projection (g := fun y => 2 * charge x y) ha hb (shift_cont x) (shift_affine x) (measurable_const.mul hm : Measurable
    (fun p => 2 * charge x p)),← h0,eq_sub_iff_add_eq,← integral_add hi hv]
  apply integral_congr_ae
  filter_upwards with y
  simp only [side,prior,applyVal,shift,after,before,charge]
  ring

theorem erase {μ : Measure State} [IsProbabilityMeasure μ] (hx : Sound μ)
    (ha : Calibrated ρ A) (hb : Calibrated σ B) (hc : Calibrated ρ C) (hd : Calibrated σ D)
    (hs : Sound (coupled A B)) (ht : Sound (coupled C D)) :
    marginal μ (coupled A B) = marginal μ (coupled C D) := by
  have hl := side_int hx hs
  have hr := side_int hx ht
  rw [marginal,marginal,integral_prod _ hl,integral_prod _ hr]
  apply integral_congr_ae
  filter_upwards [hx.live,hl.prod_right_ae,hr.prod_right_ae] with x h hu hv
  exact (projected ha hb hs x h hu).trans (projected hc hd ht x h hv).symm
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.erase
