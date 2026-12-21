module

public import SATSelectedNullTangent
@[expose] public section

/-! An exact two-mark series for the stationary response. -/

noncomputable section
namespace Response.SATSign
open Finset
open Response.SAT
open SAT.Reflection (merge secondMark rate hit merge_safe calibrated_hit costPair)
open Response.Observation (coeff)
open SATModel.Boundary (regular)
local notation "P" => SATModel.Boundary.prior
local notation "d₀" => SATModel.Boundary.rate

private theorem reverse_sub (a b : ℕ → ℕ → ℝ) (s t : ℕ) :
    reversePowers (fun i j=>a i j-b i j) s t = reversePowers a s t-reversePowers b s t := by
  simp only [reversePowers, mul_sub, sum_sub_distrib]

private theorem reverse_add (a b : ℕ → ℕ → ℝ) (s t : ℕ) :
    reversePowers (fun i j=>a i j+b i j) s t = reversePowers a s t+reversePowers b s t := by
  simp only [reversePowers, mul_add, sum_add_distrib]

def warningMomentDifference (M N : ChannelLaw) (i j : ℕ) : ℝ := mixed N i j-mixed M i j

/-- The change of warning moments is driven by the square of the true
channel moments, with the binomial complement at every index. -/
theorem warningMomentDifference_hit (μ ν : ChannelLaw) (s t : ℕ) :
    warningMomentDifference (hit μ μ) (hit ν ν) s t =
      reversePowers (fun i j=>(mixed ν i j)^2-(mixed μ i j)^2) s t := by
  unfold warningMomentDifference hit
  rw [pair_mixed, pair_mixed, reverse_sub]
  simp only [pow_two]

private theorem one_mark_fail (A M N : ChannelLaw) (s t : ℕ) :
    fail (merge A N) s t-fail (merge A M) s t =
      reversePowers (fun i j=>mixed A i j*warningMomentDifference M N i j) s t := by
  rw [fail_eq, fail_eq, ← reverse_sub]
  congr 1
  funext i j
  simp only [merge, mult_mixed, warningMomentDifference, mul_sub]

private theorem two_marks_fail (A M N : ChannelLaw) (s t : ℕ) :
    fail (merge (merge A N) N) s t-fail (merge (merge A N) M) s t-
      fail (merge (merge A M) N) s t+fail (merge (merge A M) M) s t =
      reversePowers (fun i j=>mixed A i j*(warningMomentDifference M N i j)^2) s t := by
  rw [fail_eq, fail_eq, fail_eq, fail_eq, ← reverse_sub, ← reverse_sub, ← reverse_add]
  congr 1
  funext i j
  simp only [merge, mult_mixed, warningMomentDifference]
  ring

def markedMomentResponse (A M N : ChannelLaw) (i : Index) : ℝ :=
  let s := i.1+2
  let t := i.2
  let Q := fun n k => warningMomentDifference M N n k
  coeff i.1*(fail A s t*reversePowers (fun n k=>mixed A n k*(Q n k)^2) s t+
    (reversePowers (fun n k=>mixed A n k*Q n k) s t)^2)

/-- All four placements of the two marks reduce to the exact one-arm
quadratic moment response and the opposite-arm square. -/
theorem markedMomentResponse_hasSum (d : ℝ) (A M N : ChannelLaw) (hA : SafeArm A)
    (hM : SafeArm (merge A M)) (hN : SafeArm (merge A N)) :
    HasSum (fun i : Index=>2*d^2*markedMomentResponse A M N i) (secondMark d M N A) := by
  let AN := merge A N
  let AM := merge A M
  have h₁ := (((series_total hA (merge AN N)).sub (series_total hA (merge AN M))).sub
    (series_total hA (merge AM N))).add (series_total hA (merge AM M))
  have h₂ := (((series_total hN AN).sub (series_total hN AM)).sub
    (series_total hM AN)).add (series_total hM AM)
  have he : secondMark d M N A = 2*d^2*(
      (seriesFee A (merge AN N)-seriesFee A (merge AN M)-seriesFee A (merge AM N)+seriesFee A (merge AM M))+
      (seriesFee AN AN-seriesFee AN AM-seriesFee AM AN+seriesFee AM AM)) := by
    unfold secondMark rate AN AM
    ring
  rw [he]
  refine ((h₁.add h₂).mul_left (2*d^2)).congr_fun fun i=>?_
  simp only [partialBill, markedMomentResponse]
  have hF := one_mark_fail A M N (i.1+2) i.2
  have hG := two_marks_fail A M N (i.1+2) i.2
  rw [← hF, ← hG]
  unfold AN AM
  ring

/-- Actual selected null-channel response as a convergent series, with
both copies of the input law evaluated on the same warning moments. -/
theorem selected_null_marked_response {ν : ChannelLaw} (hcal : Calibrated P ν) :
    HasSum (fun i : Index=>2*d₀^2*markedMomentResponse (armPair d₀ (End.blind P))
      (hit (End.blind P) (End.blind P)) (hit ν ν) i) (costPair d₀ (End.blind P) ν) := by
  let μ := End.blind P
  have hm : Calibrated P μ := End.blind_cal P
  have hA := hm.arm d₀
  have hSafe := regular.safe_arm d₀
  exact markedMomentResponse_hasSum d₀ (armPair d₀ μ) (hit μ μ) (hit ν ν)
    (hA.safe hSafe) (merge_safe hA (calibrated_hit hm hm) hSafe regular.avoid_safe)
    (merge_safe hA (calibrated_hit hcal hcal) hSafe regular.avoid_safe)

end Response.SATSign
