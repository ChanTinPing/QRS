module

public import SATDotRayY
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SAT Response.SAT.Reflection Response.SAT.Reflection.Ray
open Response.SATSign.Schur hiding coeff
open Response.SATModel.Field.Mesh.Ray (point coin pin pin_eval)
open Response.SATModel.Boundary (prior)
open Markov.Schur (y)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def both (p q : ℝ) (f : ℕ → ℕ → ℝ) (s t : ℕ) :=
  binTest p s (fun i => binTest q t (f i))

theorem bothed_pow (p q x y : ℝ) (s t : ℕ) :
    both p q (fun i j => (1-x)^i*(1-y)^j) s t = (1-p*x)^s * (1-q*y)^t := by
  unfold both
  simp_rw [bin_pow_right]
  rw [show (fun i => (1-x)^i*(1-q*y)^t) = (fun i => (1-q*y)^t*(1-x)^i)
    by funext i;ring,bin_pow_right,mul_comm]

theorem bothSub (p q : ℝ) (f g : ℕ → ℕ → ℝ) (s t : ℕ) :
    both p q (fun i j => f i j - g i j) s t = both p q f s t - both p q g s t := by
  simp only [both,binTest,sub_mul,sum_sub_distrib]

theorem bothCont (f : ℕ → ℕ → ℝ) (s t : ℕ) :
    Continuous (fun p : Input => both p.2.val p.1.val f s t) := by
  unfold both binTest binMass
  fun_prop

theorem both_int (p q : ℝ) (N : ChannelLaw) (s t : ℕ) :
    both p q (fail N) s t =
      ∫ x, (1-p*x.2.val)^s * (1-q*x.1.val)^t ∂N.toMeasure := by
  have hi (i j : ℕ) : Integrable (fun x : Input => (1-x.2.val)^i*(1-x.1.val)^j)
      N.toMeasure := compact_int (by fun_prop)
  simp_rw [←bothed_pow]
  unfold both binTest fail
  rw [integral_finsetSum _ (by intro i _;exact (integrable_finsetSum _
    (fun j _ => (hi i j).mul_const _)).mul_const _)]
  apply sum_congr rfl
  intro i _
  rw [integral_mul_const,integral_finsetSum _ (fun j _ => (hi i j).mul_const _)]
  simp_rw [integral_mul_const]

theorem both_fail (A N : ChannelLaw) (s t : ℕ) :
    fail (merge A N) s t = ∫ z, both z.2.val z.1.val (fail N) s t ∂A.toMeasure := by
  have he : (merge A N).toMeasure = (coupled A N).map (pairWith mult) := rfl
  have hc : Continuous (fun x : Input => (1-x.2.val)^s * (1-x.1.val)^t) := by fun_prop
  rw [fail,he,integral_map (pair_cont mult_cont).measurable.aemeasurable hc.aestronglyMeasurable,
    coupled,integral_prod (fun x : Input × Input => (1-(pairWith mult x).2.val)^s *
      (1-(pairWith mult x).1.val)^t) (compact_int (hc.comp (pair_cont mult_cont)))]
  apply integral_congr_ae
  filter_upwards with z
  simp only [both_int,pairWith,mult]

theorem both_delta (A M N : ChannelLaw)
    (s t : ℕ) :
    propagated M N A s t = ∫ z, both z.2.val z.1.val (deltaF M N) s t ∂A.toMeasure := by
  rw [propagated,deltaF,both_fail _ _,both_fail _ _,
    ←integral_sub (compact_int (bothCont _ _ _)) (compact_int (bothCont _ _ _))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => (bothSub _ _ _ _ _ _).symm)

theorem both_y (ν : ChannelLaw) (hv : Calibrated prior ν) (p q : ℝ)
    {n i j : ℕ} (hi : i < n) (hj : j < n) :
    both p q (deltaF m0 (m1 ν)) (i+2) j =
      ∑ a ∈ Markov.Schur.grid n, binMass p (i+2) (a.1+2) * binMass q j a.2 * y ν a := by
  have hb := End.blind_cal prior
  have hh := two_zero (calibrated_hit hb hb) (calibrated_hit hv hv)
  have h0 (l : ℕ) : deltaF m0 (m1 ν) 0 l = 0 := (hh l).1
  have h1 (l : ℕ) : deltaF m0 (m1 ν) 1 l = 0 := (hh l).2
  rw [both,bin_cut p _ (Nat.add_lt_add_right hi 2),sum_range_succ',sum_range_succ']
  simp only [funext h0,funext h1,show binTest q j (fun _ => 0) = 0 by simp [binTest],zero_mul,add_zero]
  rw [Markov.Schur.grid,sum_product]
  apply sum_congr rfl
  intro s _
  rw [bin_cut q _ hj,sum_mul]
  apply sum_congr rfl
  intro t _
  rw [delta_y]
  ring

#print axioms both_y
end Response.SATSign.Middle.NorthFinite.Atom.Race
