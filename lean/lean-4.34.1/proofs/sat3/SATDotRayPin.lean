module

public import SATDotRayCombine
public import SATDotPilotPrior
public import Response.SATModel.Dyadic
public import Response.SATModel.Ramp
@[expose] public section
open MeasureTheory Finset
noncomputable section
namespace Response.SATModel.Field.Mesh.Ray
open ER (Law UnitInterval)
open SATSign.Middle.NorthFinite
open Boundary (prior rate)
open scoped ENNReal
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

def point (i : Fin 62) : UnitInterval :=
  ⟨(Arms.raw i).1 / (Arms.scale:ℝ),by
    have hs : (0:ℝ) < Arms.scale := by exact_mod_cast Arms.scale_pos
    exact ⟨by positivity,(div_le_one hs).mpr (by exact_mod_cast (Arms.admissible i).2.1)⟩⟩

def coin (i : Fin 62) : ℝ := (Arms.raw i).2 / (Arms.scale:ℝ)

theorem point_pos (i : Fin 62) : 0 < (point i).val :=
  div_pos (by exact_mod_cast (Arms.admissible i).1)
    (by exact_mod_cast Arms.scale_pos)

theorem coin_nn (i : Fin 62) : 0 ≤ coin i := by unfold coin; positivity

theorem coin_sum : ∑ i, coin i = 1 := by
  unfold coin
  rw [←sum_div,←Nat.cast_sum,Arms.mass]
  exact div_self (by exact_mod_cast Arms.scale_pos.ne')

theorem point_left (i : Fin 62) : 1 - (point i).val = Arms.left i := by
  have hs : (0:ℝ) < Arms.scale := by exact_mod_cast Arms.scale_pos
  simp only [point,Arms.left,Nat.cast_sub (Arms.admissible i).2.1,one_sub_div hs.ne']

def pot (s : Finset (Fin 62)) : Measure UnitInterval :=
  ∑ i ∈ s, ENNReal.ofReal (coin i) • Measure.dirac (point i)

theorem pot_mass (s : Finset (Fin 62)) : pot s Set.univ = ∑ i ∈ s, ENNReal.ofReal (coin i) := by
  induction s using Finset.induction_on with
  | empty => simp [pot]
  | @insert i s hi ih =>
    unfold pot at *
    rw [sum_insert hi,_root_.add_apply,_root_.smul_apply,ih,sum_insert hi]
    simp

def pin : Law := ⟨pot univ,by
  constructor
  rw [pot_mass,←ENNReal.ofReal_sum_of_nonneg (fun i _ => coin_nn i),coin_sum,ENNReal.ofReal_one]⟩

theorem pot_int (s : Finset (Fin 62)) (f : UnitInterval → ℝ) : Integrable f (pot s) := by
  induction s using Finset.induction_on with
  | empty => simp [pot]
  | @insert i s hi ih =>
    unfold pot at *
    rw [sum_insert hi]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

theorem pin_live : Alive pin := by
  refine ⟨?_,pot_int univ SATSign.invValue⟩
  suffices ∀ s, ∀ᵐ x ∂pot s, 0 < x.val from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [pot]
  | @insert i s hi ih =>
    unfold pot at *
    rw [sum_insert hi,ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simpa using point_pos i) _,ih⟩

theorem pin_eval (f : UnitInterval → ℝ) :
    (∫ x, f x ∂pin.toMeasure) = ∑ i, coin i * f (point i) := by
  suffices ∀ s, (∫ x, f x ∂pot s) = ∑ i ∈ s, coin i * f (point i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [pot]
  | @insert i s hi ih =>
    have hs := pot_int s f
    unfold pot at *
    rw [sum_insert hi,integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) hs,
      integral_smul_measure,integral_dirac,ih,smul_eq_mul,ENNReal.toReal_ofReal (coin_nn i),
      sum_insert hi]

theorem pin_hit (k : ℕ) : hit pin k = sharp k := by
  simp only [hit,pin_eval,point_left,sharp,coin]

theorem ramp_sq (n : ℕ) :
    ∑ i ∈ range n,(hit trial (i+1)-hit (adjusted rate) (i+1))^2 ≤ (0.00000000001:ℝ)^2 := by
  obtain ⟨hs,hu⟩ := spectrum_total trial_alive
  have hv := ((hs.sum_le_tsum (range n) (fun i _ => (spectrum_mem trial_alive i).1)).trans
    hu).trans pilot_cap.1
  have h (i : ℕ) :
      (hit trial (i+1) - hit (adjusted rate) (i+1))^2 ≤
        (0.000000000008:ℝ)^2 * coord (spectrum trial) i := by
    rw [hit_coord trial_alive,hit_coord (adjusted_alive _),
      ramp_spectrum Boundary.rate_mem,coord_smul,
      show ∀ x y : ℝ, x-y*x = -(y-1)*x by intros;ring,mul_pow,neg_sq]
    have hp := spectrum_mem trial_alive i
    apply mul_le_mul _ _ (sq_nonneg _) (sq_nonneg _)
    · rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (fraction_std Boundary.rate_mem).2 _
    · nlinarith only [hp.1,hp.2]
  refine (sum_le_sum (s:=range n) (fun i _ => h i)).trans ?_
  rw [←mul_sum]
  linarith only [hv]

theorem first_sq (n : ℕ) :
    ∑ i ∈ range n, (hit (warning prior) (i+1)-hit (adjusted rate) (i+1))^2 ≤
      (0.00000098201:ℝ)^2 := by
  have h := sum_two (f:=fun j => moment prior (j+1)^2-hit trial (j+1))
    (g:=fun j => hit trial (j+1)-hit (adjusted rate) (j+1))
    (a:=0.000000982) (b:=0.00000000001)
    (by norm_num) (by norm_num) (pilot_error n) (ramp_sq n)
  simp only [sub_add_sub_cancel] at h
  simp_rw [hit_warning Boundary.regular]
  exact h.trans (by norm_num)

#print axioms first_sq
end Response.SATModel.Field.Mesh.Ray
