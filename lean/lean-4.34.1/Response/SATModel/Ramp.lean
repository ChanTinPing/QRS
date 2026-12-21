module

public import Response.SATModel.UnitBound
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

/-- Separate the null column *before* rescaling the non-null part.
The signed affine ratio between the two pilot spectra may exceed one. -/
def activeSlots := pilot.dropLast
def activeProb : ℝ := 0.901483592135401364
def central := (lo+hi)/2
def fraction (d : ℝ) := central/d
def ramp (d : ℝ) := fraction d*activeProb

theorem active_mass : purse activeSlots = 901483592135401364 := by decide +kernel
theorem ap : 0 < purse activeSlots := by rw [active_mass]; decide

def nonzero := law activeSlots ap
def adjusted (d : ℝ) := blend Field.idle nonzero (ramp d)

theorem decompose (f : Slot → ℝ) :
    (pack pilot).total f = (pack activeSlots).total f +
      98516407864598636 * f (0,98516407864598636) := by
  have h (l : Table) (x : Slot) : (pack (l ++ [x])).total f =
      (pack l).total f + (x.2:ℝ)*f x := by
    induction l with
    | nil => simp [pack,Batch.rows,Batch.sumReal]
    | cons p l ih =>
      change (p.2:ℝ)*f p + (pack (l ++ [x])).total f =
        (p.2:ℝ)*f p + (pack l).total f + _
      rw [ih,add_assoc]
  rw [show pilot = activeSlots ++ [(0,98516407864598636)] by decide +kernel,h]
  norm_num

theorem active_interval : activeProb ∈ Set.Icc (0:ℝ) 1 := by
  norm_num [activeProb]

theorem remove_idle : trial = blend Field.idle nonzero activeProb := by
  apply moment_ext
  intro n
  rw [moment_blend active_interval,idle_moment]
  have h : (position 0).val = 1 := pow_zero _
  unfold moment trial nonzero
  rw [law_eval,law_eval,pilot_mass,active_mass,decompose]
  simp only [h,one_pow]
  unfold activeProb
  push_cast
  ring

variable {d : ℝ}

theorem central_rates : central ∈ Rates :=
  ⟨by unfold central;linarith only [ordered], by unfold central;linarith only [ordered]⟩

theorem fraction_std (hd : d ∈ Rates) :
    0 < fraction d ∧ |fraction d - 1| ≤ 0.000000000008 := by
  have hpd := pad_pos (rates_band hd)
  have hpc := pad_pos (rates_band central_rates)
  refine ⟨div_pos hpc hpd,?_⟩
  rw [abs_le]
  obtain ⟨hl,hu⟩ := hd
  unfold fraction central
  unfold lo hi lower upper at *
  constructor <;> field_simp <;> linarith only [hl,hu]

theorem ramp_interval (hd : d ∈ Rates) : ramp d ∈ Set.Icc (0:ℝ) 1 := by
  unfold ramp activeProb
  have hr := fraction_std hd
  exact ⟨by linarith only [hr.1], by linarith only [(abs_le.mp hr.2).2]⟩

theorem adjusted_alive (d : ℝ) : Alive (adjusted d) :=
  idle_live.blend_all (law_alive _ _) _

theorem arm_adjust (hd : d ∈ Rates) : arm d (adjusted d) = arm central trial := by
  apply moment_ext
  intro n
  have hpd := pad_pos (rates_band hd)
  rw [arm_moment hpd.le,arm_moment (pad_pos (rates_band central_rates)).le,
    remove_idle,adjusted,moment_blend (ramp_interval hd),moment_blend active_interval,idle_moment]
  congr 1
  unfold ramp fraction
  field_simp
  ring

theorem no_idle : spectrum Field.idle = 0 := by
  apply coord_ext
  intro n
  rw [spectrum_coord idle_live]
  simp [Field.idle,fullValue,coord]

theorem active_live : Alive nonzero := law_alive _ _

theorem ramp_spectrum (hd : d ∈ Rates) :
    spectrum (adjusted d) = fraction d • spectrum trial := by
  rw [adjusted,remove_idle,blend_spectrum idle_live active_live active_interval,
    blend_spectrum idle_live active_live (ramp_interval hd),no_idle,smul_zero,smul_zero,
    zero_add,zero_add,smul_smul,ramp]

theorem ramp_price (hd : d ∈ Rates) :
    reciprocal (adjusted d) ≤ 5 := by
  have h (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      reciprocal (blend Field.idle nonzero u) = 1-u+u*reciprocal nonzero := by
    rw [reciprocal,integral_blend hu idle_live.2 active_live.2]
    have h₁ : (∫ z,SATSign.invValue z ∂Field.idle.toMeasure) = 1 := by
      simp [Field.idle,SATSign.invValue,fullValue]
    rw [h₁,mul_one];rfl
  have h₁ := pilot_cap.1
  rw [remove_idle,h _ active_interval] at h₁
  have h₂ : reciprocal nonzero ≤ 2 := by unfold activeProb at h₁;linarith only [h₁]
  rw [adjusted,h _ (ramp_interval hd)]
  have hp := ramp_interval hd
  linarith only [hp.2,mul_le_mul_of_nonneg_left h₂ hp.1]

theorem ramp_cost (hd : d ∈ Rates) :
    ‖spectrum (adjusted d)-spectrum trial‖ ≤ 0.000000000010 := by
  have h : ‖spectrum trial‖ ≤ 1.2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← real_inner_self_eq_norm_sq]
    obtain ⟨hs,hu⟩ := spectrum_total trial_alive
    refine le_trans ?_ (hu.trans (pilot_cap.1.trans (by norm_num : (1.384:ℝ) ≤ 1.2^2)))
    refine hasSum_le (fun n => ?_) (coord_inner _ _) hs.hasSum
    have hg := spectrum_mem trial_alive n
    exact (div_le_self (mul_nonneg hg.1 hg.1) (by simp)).trans
      (mul_le_of_le_one_right hg.1 hg.2)
  rw [ramp_spectrum hd,show fraction d • spectrum trial - spectrum trial =
    (fraction d - 1) • spectrum trial from by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (fraction_std hd).2 h (norm_nonneg _) (by norm_num)).trans (by norm_num)

#print axioms arm_adjust
#print axioms ramp_cost
#print axioms ramp_price
end Response.SATModel.Field.Mesh
