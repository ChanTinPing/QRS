module

public import SATDotRayCharge
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection.Ray
open SATSign.Schur hiding coeff
open Observation
set_option maxHeartbeats 2000000

def geo (p : ℝ) (n : ℕ) := ∑ i ∈ range n, (1-p)^i

theorem colBin {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (n k : ℕ) :
    ∑ i ∈ range n, binMass p i k ≤ geo p n := by
  induction n generalizing k with
  | zero => simp [geo]
  | succ n ih =>
    cases k with
    | zero => simp [binMass,geo]
    | succ k =>
      rw [sum_range_succ',show binMass p 0 (k+1) = 0 by simp [binMass],add_zero]
      simp_rw [binMass_succ p _ (k+1),Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left (ih k) hp)).trans ?_
      rw [←add_mul,sub_add_cancel,one_mul,geo,geo,sum_range_succ]
      exact le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr hq) _)

theorem cutBin {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, (binTest p i f)^2) ≤ geo p n * ∑ j ∈ range n, f j^2 := by
  apply (sum_le_sum (s:=range n) (fun i _ => jensenBin hp hq f i)).trans
  rw [sum_congr rfl (fun i hi => bin_cut p (fun j => (f j)^2) (mem_range.mp hi)),sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [←mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (colBin hp hq n j) (sq_nonneg _)

theorem coeff_cap (n : ℕ) : ∑ i ∈ range n, Observation.coeff i ≤ 1 := by
  have h : ∑ i ∈ range n, Observation.coeff i = 1-1/((n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,Observation.coeff,Nat.cast_succ]
      field_simp
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

def sample (f : ℕ → ℝ) (p q : ℝ) (s t : ℕ) :=
  binTest p s (fun i => binTest q t (fun j => f (i+j)))

theorem sample_near (p q : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (f : ℕ → ℝ) (d : ℝ) (he : ∀ m : ℕ, ∑ i ∈ range m, f i^2 ≤ d^2) :
    charge n (sample f p q) ≤ geo q n * d^2 := by
  have hg : 0 ≤ geo q n := sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr hq.2) _
  have h (s : ℕ) : ∑ t ∈ range n, (sample f p q s t)^2 ≤ geo q n * d^2 := by
    apply (sum_le_sum (s:=range n) (fun t _ => jensenBin hp.1 hp.2
      (fun i => binTest q t (fun j => f (i+j))) s)).trans
    unfold binTest
    rw [sum_comm]
    have hs (i : ℕ) : ∑ t ∈ range n, (binTest q t (fun j => f (i+j)))^2 ≤ geo q n * d^2 := by
      refine (cutBin hq.1 hq.2 n _).trans (mul_le_mul_of_nonneg_left ?_ hg)
      have hb := he (i+n)
      rw [sum_range_add] at hb
      exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans hb
    refine (sum_le_sum (g:=fun i => geo q n * d^2 * binMass p s i) (fun i _ => ?_)).trans ?_
    · rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (hs i) (binMass_nonneg hp.1 hp.2 s i)
    · rw [←mul_sum]
      have h1 := binTest_const_one p s
      simp only [binTest,one_mul] at h1
      rw [h1,mul_one]
  refine (sum_le_sum (s:=range n) (g:=fun i => Observation.coeff i * (geo q n * d^2))
    (fun i _ => ?_)).trans ?_
  · rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (h (i+2)) (by unfold Observation.coeff;positivity)
  · rw [←sum_mul]
    exact mul_le_of_le_one_left (by positivity) (coeff_cap n)

#print axioms sample_near
end Response.SAT.Reflection.Ray
