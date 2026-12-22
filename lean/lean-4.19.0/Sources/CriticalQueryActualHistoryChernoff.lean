module

public import CriticalQueryActualSignedDrift
public import CriticalQueryAdaptiveChernoff
public import CriticalQueryFixedSampleMarkedLaw
@[expose] public section

/-!
# Genuine history-conditional concentration for a terminal FIFO batch
All measures below are expectations over one uniform finite retained set.
The conditioning is the complete already read transcript, input before the
new batch. No iid approximation or unproved conditional kernel is needed.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable section

theorem traceCursor_quota (U : Finset V) (k : ℕ) (zs : List (Observation V))
    (hz : feasible U k zs) : (traceCursor U k zs).2 ≤ (traceCursor U k zs).1.card := by
  induction zs generalizing U k with
  | nil => simpa only [traceCursor,feasible] using hz
  | cons z zs ih =>
    cases z with
    | batch B H =>
      simp only [feasible] at hz
      simpa only [traceCursor] using ih _ _ hz.2.2.2.2.2
    | restart x =>
      cases k with
      | zero => exact False.elim hz
      | succ k =>
        simp only [feasible] at hz
        simpa only [traceCursor,Nat.add_sub_cancel] using ih _ _ hz.2.2

/-- The true history-conditional MGF of any actual fresh candidate list.
Its bound uses the current hidden quota, not nominal r/n. -/
theorem historical_batch_mgf (W : Finset V) (r : ℕ) (zs : List (Observation V))
    (hz : feasible W r zs) (hp : sliceMean W r (eagerWeight (fun _ => 1) zs) ≠ 0)
    (h : V → ℝ) (xs : List V) (b θ : ℝ) (hb : 0 ≤ b) (htheta : |θ| * (2*b) ≤ 1)
    (hn : xs.Nodup) (hxs : ∀ x ∈ xs, x ∈ (traceCursor W r zs).1)
    (hsize : xs.length < (traceCursor W r zs).1.card)
    (hbound : ∀ x ∈ xs, |h x| ≤ b) :
    let U := (traceCursor W r zs).1
    let k := (traceCursor W r zs).2
    sliceMean W r (eagerWeight (fun S => Real.exp (θ*centeredScore h xs U k S)) zs) /
      sliceMean W r (eagerWeight (fun _ => 1) zs) ≤
      Real.exp (4*θ^2*b^2*(k : ℝ)*xs.length/((U.card-xs.length : ℕ) : ℝ)) := by
  dsimp only
  rw [eager_posterior _ W r zs hz hp]
  exact signed_batch_mgf h xs _ _ hn hxs hsize (traceCursor_quota W r zs hz) b θ hb htheta hbound

omit [DecidableEq V] in
theorem sliceMean_chernoff (U : Finset V) (k : ℕ) (f : Finset V → ℝ)
    (s θ C : ℝ) (hθ : 0 ≤ θ) [DecidablePred (fun S => s ≤ f S)]
    (hm : sliceMean U k (fun S => Real.exp (θ*f S)) ≤ Real.exp C) :
    sliceMean U k (fun S => if s≤f S then 1 else 0) ≤ Real.exp (C-θ*s) := by
  have he : sliceMean U k (fun S => if s≤f S then (1:ℝ) else 0) ≤
      sliceMean U k (fun S => Real.exp (-θ*s)*Real.exp (θ*f S)) := by
    apply sliceMean_mono
    intro S
    by_cases hs : s ≤ f S
    · rw [ite_eq_left hs,← Real.exp_add,← Real.exp_zero]
      have h0 : 0 ≤ θ*f S-θ*s := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hs hθ)
      apply Real.exp_le_exp.mpr
      linarith
    · rw [ite_eq_right hs]
      positivity
  rw [sliceMean_smul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)).trans_eq (by
    rw [← Real.exp_add]
    congr 1; ring))

/-- Tail for a complete raw child list under actual conditioning. Under a
bounded m k/(N-m) and bounded m k/N this yields the O(log n) maximum list
length after a union bound over the deterministic horizon. -/
theorem actual_batch_children_tail (W : Finset V) (r : ℕ) (zs : List (Observation V))
    (hz : feasible W r zs) (hp : sliceMean W r (eagerWeight (fun _ => 1) zs) ≠ 0)
    (xs : List V) (hn : xs.Nodup) (hxs : ∀ x ∈ xs, x ∈ (traceCursor W r zs).1)
    (hsize : xs.length < (traceCursor W r zs).1.card) (L : ℝ) :
    let U := (traceCursor W r zs).1
    let k := (traceCursor W r zs).2
    sliceMean W r (eagerWeight (fun S => if L ≤ rawScore (fun _ => 1) xs S then 1 else 0) zs) /
      sliceMean W r (eagerWeight (fun _ => 1) zs) ≤
      Real.exp ((k : ℝ)*xs.length/((U.card-xs.length : ℕ) : ℝ) +
        ((k : ℝ)/U.card)*xs.length/2 - L/2) := by
  classical
  dsimp only
  rw [eager_posterior _ W r zs hz hp]
  let U := (traceCursor W r zs).1
  let k := (traceCursor W r zs).2
  let h : V → ℝ := fun _ => 1
  let q := ((k : ℝ)/U.card)
  let v := ((k : ℝ)*xs.length/((U.card-xs.length : ℕ) : ℝ))
  have hscore (S : Finset V) : centeredScore h xs U k S = rawScore h xs S - q*xs.length := by
    simp [centeredScore,h,q,List.sum_replicate,nsmul_eq_mul]
  have hm := signed_batch_mgf h xs U k hn hxs hsize (traceCursor_quota W r zs hz)
    (1:ℝ) (1/2) (by norm_num) (by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]; norm_num) (fun x _ => by simp [h])
  have hv := sliceMean_chernoff U k (centeredScore h xs U k) (L-q*xs.length) (1/2) v
    (by norm_num) (hm.trans (by
      apply le_of_eq
      congr 1
      dsimp only [v]
      ring))
  have hf :
      (fun S => if L ≤ rawScore h xs S then (1:ℝ) else 0) =
        fun S => if L-q*xs.length ≤ centeredScore h xs U k S then 1 else 0 := by
    funext S
    simp [hscore]
  rw [show (fun S => if L ≤ rawScore (fun _ : V => 1) xs S then (1:ℝ) else 0) =
    (fun S => if L ≤ rawScore h xs S then (1:ℝ) else 0) from rfl, hf]
  exact hv.trans (by
    apply le_of_eq
    congr 1
    dsimp only [v,q]
    ring)

#print axioms historical_batch_mgf
#print axioms actual_batch_children_tail
end
end JSP960.CriticalQuery.FixedSample

