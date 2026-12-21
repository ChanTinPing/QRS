module

public import SATDotRayBatch
public import SATDotRayPin
public import Response.SAT.FixedEnd
@[expose] public section
open Finset MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Response.SAT.Reflection.Ray
open ER (Law)
open SATModel
open SATModel.Field (Alive warning word)
open SATModel.Field.Mesh.Ray (sharp pin pin_hit pin_live first_sq direct_sq pilot_budget)
open End (blind blind_eq blind_cal)
set_option maxHeartbeats 2500000

variable {X Y : Law}

theorem blind_live (hx : Alive X) : Live (blind X) :=
  ⟨X,hx,blind_cal _,blind_eq _⟩

theorem blind_batch (d : ℝ) (X : Law) :
    batch d (blind X) = blind (Field.arm d X) := by
  have he (j : ℕ) : ∀ᵐ x ∂(stepLaw (blind X) j).toMeasure, x.2.val = x.1.val := by
    induction j with
    | zero => simp [stepLaw]
    | succ j ih => exact End.diagonal.push mult_cont End.diagonal.prod ih (blind_eq _)
  have hc (j : ℕ) : Calibrated (word X j) (stepLaw (blind X) j) := by
    induction j with
    | zero =>
      intro g _
      simp [word,stepLaw]
    | succ j ih => exact ih.push (blind_cal _) mult_cont mult_affine
  have hd : ∀ᵐ x ∂(batch d (blind X)).toMeasure, x.2.val = x.1.val := by
    change ∀ᵐ x ∂Measure.sum (fun j => ENNReal.ofReal (ER.poissonMass (max d 0) j) •
      (stepLaw (blind X) j).toMeasure), x.2.val = x.1.val
    exact Measure.ae_sum_iff.mpr fun j => Measure.ae_smul_measure (he j) _
  exact mixed_ext fun s t => (End.diag_moment (poisson_calibrated hc d) hd s t).trans
    (End.diag_moment (blind_cal _) (blind_eq _) s t).symm

theorem blind_warning (X : Law) :
    hit (blind X) (blind X) = blind (warning X) :=
  mixed_ext fun s t => (End.diag_moment (calibrated_hit (blind_cal X) (blind_cal X))
    (End.diagonal.push avoid_cont End.diagonal.warn (blind_eq X) (blind_eq X)) s t).trans
    (End.diag_moment (blind_cal _) (blind_eq _) s t).symm

theorem true_mark {M : ChannelLaw} (hm : Calibrated X M) (i : ℕ) :
    fail M 0 i = Field.Mesh.hit X i := by
  simpa only [fail,pow_zero,one_mul,Field.Mesh.hit] using
    (hm (fun x => (1-x.val)^i) (by fun_prop)).1

theorem blind_gap {d : ℝ} (h : ∀ n : ℕ, ∑ i ∈ range n,
    (Field.Mesh.hit X (i+1)-Field.Mesh.hit Y (i+1))^2 ≤ d^2) :
    gap (blind X) (blind Y) d := by
  intro n
  simp_rw [true_mark (blind_cal X),true_mark (blind_cal Y)]
  cases n with
  | zero => simpa only [range_zero,sum_empty] using sq_nonneg d
  | succ n =>
    rw [sum_range_succ']
    simpa [Field.Mesh.hit] using h n

theorem truth_light {M : ChannelLaw} (hm : calibrated Boundary.prior M) : light M := by
  intro n
  have h : Calibrated (warning Boundary.prior) M := hm
  simp_rw [true_mark h,Field.Mesh.hit_warning SATModel.Boundary.regular]
  cases n with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ',show SATModel.moment Boundary.prior 0 = 1 by simp [SATModel.moment]]
    linarith only [pilot_budget n]

theorem truth_rate : Boundary.rate ≤ 6.40018 := by
  have h := SATModel.Boundary.rate_mem.2
  norm_num [Field.hi,Field.upper] at h
  linarith only [h]

theorem truth_real {ν : ChannelLaw} (hv : Calibrated Boundary.prior ν) :
    Q (hit (blind Boundary.prior) (blind Boundary.prior)) (hit ν ν) (armPair Boundary.rate (blind Boundary.prior)) ≤
      Q (hit (blind Boundary.prior) (blind Boundary.prior)) (hit ν ν) (blind pin) +
      0.0002 * P (hit (blind Boundary.prior) (blind Boundary.prior)) (hit ν ν)
        (pureArm (hit (blind Boundary.prior) (blind Boundary.prior))) (pureArm (hit (blind Boundary.prior) (blind Boundary.prior))) +
      2 * 0.0000152^2 / 0.0002 := by
  have hm := calibrated_hit (blind_cal Boundary.prior) (blind_cal Boundary.prior)
  have hn := calibrated_hit hv hv
  have ha := Field.alive_warning SATModel.Boundary.regular
  have hb := Field.Mesh.adjusted_alive Boundary.rate
  have hd := SATModel.Boundary.rate_pos.le
  have hu := blind_live (ha.compound hd)
  have ht := blind_live (hb.compound hd)
  rw [←blind_batch] at hu ht
  have hg : gap (batch Boundary.rate (blind (Field.Mesh.adjusted Boundary.rate))) (blind pin) 0.000000073 := by
    rw [blind_batch, Field.Mesh.arm_adjust SATModel.Boundary.rate_mem]
    apply blind_gap
    intro n
    simp_rw [pin_hit]
    exact direct_sq n
  have h := real_substitution SATModel.Boundary.regular hm hn (truth_light hm) (truth_light hn)
    (blind_live ha) (blind_live hb) (blind_live pin_live) hu ht hd truth_rate (blind_gap first_sq) hg
  rw [←batch_hit,blind_warning]
  rw [blind_warning] at h
  exact h

#print axioms truth_real
end Response.SAT.Reflection.Ray
