module

public import SATDotRayPull
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SAT Response.SAT.Reflection Response.SAT.Reflection.Ray
open Response.SATSign.Schur (binMass binMass_nonneg)
open Response.SATModel.Field.Mesh.Ray (point coin pin pin_eval point_pos coin_nn)
open Response.SATModel.Boundary (prior)
open Markov.Schur (y)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


def shown (ν Q0 : ChannelLaw) (o : ix) :=
  Observation.coeff o.1 * propagated m0 (m1 ν) (merge ref Q0) (o.1+2) o.2 *
   fail ref (o.1+2) o.2

def probe (ν : ChannelLaw) (o : ix) (i : Fin 62) (z : Input) :=
  both ((point i).val*z.2.val) ((point i).val*z.1.val)
    (deltaF m0 (m1 ν)) (o.1+2) o.2

theorem probe_read (ν Q0 : ChannelLaw) (o : ix) :
    propagated m0 (m1 ν) (merge ref Q0) (o.1+2) o.2 =
    ∑ i, coin i * ∫ z, probe ν o i z ∂Q0.toMeasure := by
  let f := fun z : Input => both z.2.val z.1.val (deltaF m0 (m1 ν)) (o.1+2) o.2
  have hf : Continuous f := bothCont _ _ _
  have he : (merge ref Q0).toMeasure = (coupled ref Q0).map (pairWith mult) := rfl
  have hx : ref.toMeasure = pin.toMeasure.map (fun x => (x,x)) := rfl
  rw [both_delta,he,integral_map (pair_cont mult_cont).measurable.aemeasurable hf.aestronglyMeasurable,
    coupled,integral_prod (fun x => f (pairWith mult x)) (compact_int (hf.comp (pair_cont mult_cont)))]
  have hm : Integrable (fun z => ∫ w, f (pairWith mult (z,w)) ∂Q0.toMeasure) ref.toMeasure := (compact_int (P := ref.toMeasure.prod Q0.toMeasure)
    (hf.comp (pair_cont mult_cont))).integral_prod_left
  rw [hx] at hm ⊢
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable,pin_eval]
  rfl

theorem ref_fail (s t : ℕ) :
    fail ref s t = ∑ i, coin i * (1-(point i).val)^(s+t) := by
  have hx : ref.toMeasure = pin.toMeasure.map (fun x => (x,x)) := rfl
  have hc : Continuous (fun z : Input => (1-z.2.val)^s * (1-z.1.val)^t) := by fun_prop
  rw [fail,hx,integral_map (by fun_prop) hc.aestronglyMeasurable,pin_eval]
  simp_rw [pow_add]

theorem step_row (ν : ChannelLaw) (hv : Calibrated prior ν) (x : Arms.Idx) (o : ix)
    {n : ℕ} (hi : o.1 < n) (hj : o.2 < n) (z : Input) :
    ∑ a ∈ Markov.Schur.grid n, y ν a * step x o a z =
    Observation.coeff o.1 * fade x^(o.1+2+o.2) * probe ν o x.1 z := by
  unfold probe
  rw [both_y ν hv _ _ hi hj,mul_sum]
  apply sum_congr rfl
  intro a _
  unfold step transition active
  ring

theorem tray_grid (ν : ChannelLaw) (hv : Calibrated prior ν) (Q0 : ChannelLaw) (o : ix)
    {n : ℕ} (hi : o.1 < n) (hj : o.2 < n) :
    ∑ a ∈ Markov.Schur.grid n, tray ν Q0 o a = shown ν Q0 o := by
  have h (x : Arms.Idx) :
      ∑ a ∈ Markov.Schur.grid n, y ν a * (Arms.w x * ∫ z, step x o a z ∂Q0.toMeasure)
        = Arms.w x * (Observation.coeff o.1 * fade x^(o.1+2+o.2) *
          ∫ z, probe ν o x.1 z ∂Q0.toMeasure) := by
    rw [←integral_const_mul,←integral_const_mul]
    simp_rw [←step_row ν hv x o hi hj,mul_sum]
    rw [integral_finsetSum _ (fun a _ =>
      ((compact_int (step_cont x o a)).const_mul _).const_mul _)]
    simp_rw [integral_const_mul]
    apply sum_congr rfl
    intro a _
    ring
  simp only [tray,mul_sum]
  rw [sum_comm]
  simp_rw [h]
  rw [Fintype.sum_prod_type,shown,probe_read,ref_fail,mul_sum _ _ (Observation.coeff o.1),sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [←pair_coin,fade]
  ring

theorem tray_sum (ν : ChannelLaw) (hv : Calibrated prior ν) (Q0 : ChannelLaw) (o : ix) :
    HasSum (tray ν Q0 o) (shown ν Q0 o) := by
  let n := o.1+o.2+1
  rw [←tray_grid ν hv Q0 o (n:=n) (by omega) (by omega)]
  apply hasSum_sum_of_ne_finset_zero
  intro a ha
  by_cases hi : o.1 < a.1
  · simp [tray,step,transition,binMass,Nat.choose_eq_zero_of_lt (Nat.add_lt_add_right hi 2)]
  have hj : o.2 < a.2 := by
    simp only [Markov.Schur.grid,mem_product,mem_range] at ha
    omega
  simp [tray,step,transition,binMass,Nat.choose_eq_zero_of_lt hj]

#print axioms tray_sum
end Response.SATSign.Middle.NorthFinite.Atom.Race
