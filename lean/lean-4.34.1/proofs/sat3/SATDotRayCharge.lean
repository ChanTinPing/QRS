module

public import SATDotRaySup
public import SATDotRayGram
public import SATDotRayThin
@[expose] public section

open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection.Ray
open SATSign.Schur hiding coeff
open Observation
open ER (Law UnitInterval)
set_option maxHeartbeats 2000000

def charge (n : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, Observation.coeff i * (f (i+2) j)^2

def shift (p : ℝ) (f : ℕ → ℕ → ℝ) (s t : ℕ) :=
  binTest p s (fun i => binTest p t (f i))

theorem shift_near {p : ℝ} (hp : 0 < p) (hq : p ≤ 1) (n : ℕ)
    (f : ℕ → ℕ → ℝ) (h₀ : ∀ i, f 0 i = 0) (h₁ : ∀ i, f 1 i = 0) :
    charge n (shift p f) ≤ charge n f := by
  rw [charge,charge,sum_comm]
  have h (t : ℕ) : (∑ i ∈ range n, Observation.coeff i * (shift p f (i+2) t)^2) ≤
      p * (∑ i ∈ range n, Observation.coeff i * (binTest p t (f (i+2)))^2) :=
    left_sum hp hq n (fun i => binTest p t (f i)) (by simp [binTest,h₀]) (by simp [binTest,h₁])
  refine (sum_le_sum (s:=range n) (fun t _ => h t)).trans ?_
  rw [←mul_sum,sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sum,←mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (right_sum hp hq n _) (by unfold Observation.coeff; positivity)

def deltaF (M N : ChannelLaw) (s t : ℕ) := fail N s t - fail M s t

variable {ρ σ : Law} {M N A B : ChannelLaw}

theorem two_zero (hm : Calibrated ρ M) (hn : Calibrated ρ N) (t : ℕ) :
    deltaF M N 0 t = 0 ∧ deltaF M N 1 t = 0 := by
  let g : UnitInterval → ℝ := fun x => (1-x.val)^t
  have hg : Continuous g := by unfold g;fun_prop
  have h (A : ChannelLaw) : fail A 1 t =
      (∫ x, g x.1 ∂A.toMeasure) - (∫ x, x.2.val*g x.1 ∂A.toMeasure) := by
    rw [←integral_sub (show Integrable (fun x : Input => g x.1) A.toMeasure from compact_int (hg.comp continuous_fst))
      (show Integrable (fun x : Input => x.2.val*g x.1) A.toMeasure from
        compact_int (by unfold g;fun_prop))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by unfold g;ring
  refine ⟨sub_eq_zero.mpr ?_,sub_eq_zero.mpr ?_⟩
  · simpa only [fail,pow_zero,one_mul,g] using (hn g hg).1.trans (hm g hg).1.symm
  rw [h,h,(hn g hg).1,(hm g hg).1,(hn g hg).2,(hm g hg).2]

theorem square_top : Tendsto (fun n => (range n) ×ˢ (range n)) atTop atTop :=
  tendsto_finsetProd_atTop.comp (by rw [←prod_atTop_atTop_eq];exact tendsto_finset_range.prodMk tendsto_finset_range)

def propagated (M N A : ChannelLaw) := deltaF (merge A M) (merge A N)

theorem P_series (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) (B : ChannelLaw) :
    HasSum (fun i : Index => Observation.coeff i.1 * propagated M N A (i.1+2) i.2 *
      propagated M N B (i.1+2) i.2) (P M N A B) := by
  have x := series_total (merge_safe ha hn hs hr.avoid_safe)
  have y := series_total (merge_safe ha hm hs hr.avoid_safe)
  refine ((((x (merge B N)).sub (x (merge B M))).sub (y (merge B N))).add (y (merge B M))).congr_fun ?_
  intro i
  simp only [partialBill,propagated,deltaF]
  ring

theorem P_lim (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N) (ha : Live A) :
    Tendsto (fun n => charge n (propagated M N A)) atTop (𝓝 (P M N A A)) := by
  obtain ⟨_,hs,h,-⟩ := ha
  have ht := (P_series hr hm hn hs h A).comp square_top
  simpa only [Function.comp_def,sum_product,charge,sq,mul_assoc] using ht

#print axioms P_lim
end Response.SAT.Reflection.Ray
