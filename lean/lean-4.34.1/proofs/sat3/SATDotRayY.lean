module

public import SATDotRayTruth
public import SATDotRayBudget
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SAT
open Response.SAT.Reflection Response.SAT.Reflection.Ray
open Response.SATSign.Schur (binMass binTest)
open Response.SATSign.DotMoment
open Response.SATModel.Field.Mesh.Ray (point coin pin pin_eval)
open Response.SATModel.Boundary (prior)
open Markov.Schur (y)
set_option maxHeartbeats 1600000

def m0 := hit (End.blind prior) (End.blind prior)
def m1 (ν : ChannelLaw) := hit ν ν
def ref := End.blind pin

theorem pass (μ : ChannelLaw) (s t : ℕ) :
    fail (hit μ μ) s t = (mixed μ s t)^2 := by
  have he : (hit μ μ).toMeasure = (coupled μ μ).map (pairWith avoid) := rfl
  have hc : Continuous (fun p : Input => (1-p.2.val)^s * (1-p.1.val)^t) := by fun_prop
  rw [fail,he,integral_map (pair_cont avoid_cont).measurable.aemeasurable hc.aestronglyMeasurable]
  have hh (p : Input × Input) :
      (1-(pairWith avoid p).2.val)^s * (1-(pairWith avoid p).1.val)^t =
      mono s t p.1 * mono s t p.2 := by
    simp only [mono,pairWith,avoid,stay,sub_sub_cancel,mul_pow]
    ring
  simp only [hh,coupled,sq,mixed]
  exact integral_prod_mul _ _

theorem delta_y (ν : ChannelLaw) (s t : ℕ) :
    deltaF m0 (m1 ν) (s+2) t = y ν (s,t) := by
  rw [deltaF,m0,m1,pass,pass,End.diag_moment (End.blind_cal _) (End.blind_eq _)]
  rfl

theorem unit_energy (ν : ChannelLaw) (n : ℕ) :
    Reflection.Ray.charge n (deltaF m0 (m1 ν)) = Flux.energy n n (Flux.response ν) := by
  simp only [Reflection.Ray.charge,Flux.energy,delta_y,y,Observation.coeff,weight]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem ref_eval (f : ℝ → ℝ) (hf : Continuous (fun z : Input => f z.1.val)) :
    (∫ z, f z.1.val ∂ref.toMeasure) = ∑ i, coin i * f (point i).val := by
  have hx : ref.toMeasure = pin.toMeasure.map (fun x => (x,x)) := rfl
  rw [hx,integral_map (by fun_prop) hf.aestronglyMeasurable,pin_eval]

theorem thin_y (ν : ChannelLaw) (hv : Calibrated prior ν) (p : ℝ)
    {n i j : ℕ} (hi : i < n) (hj : j < n) :
    shift p (deltaF m0 (m1 ν)) (i+2) j =
      ∑ a ∈ Markov.Schur.grid n, binMass p (i+2) (a.1+2) * binMass p j a.2 * y ν a := by
  have hb := End.blind_cal prior
  have hh := two_zero (calibrated_hit hb hb) (calibrated_hit hv hv)
  have h0 (l : ℕ) : deltaF m0 (m1 ν) 0 l = 0 := (hh l).1
  have h1 (l : ℕ) : deltaF m0 (m1 ν) 1 l = 0 := (hh l).2
  rw [Reflection.Ray.shift,bin_cut p _ (Nat.add_lt_add_right hi 2),sum_range_succ',sum_range_succ']
  simp only [funext h0,funext h1,show binTest p j (fun _ => 0) = 0 by simp [binTest],zero_mul,add_zero]
  rw [Markov.Schur.grid,sum_product]
  apply sum_congr rfl
  intro s _
  rw [bin_cut p _ hj,sum_mul]
  apply sum_congr rfl
  intro t _
  rw [delta_y]
  ring

#print axioms thin_y
end Response.SATSign.Middle.NorthFinite.Atom.Race
