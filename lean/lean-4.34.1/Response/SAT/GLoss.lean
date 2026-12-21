module

public import Response.SAT.MarkCost
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Green
open Reflection Observation
variable {p q : ℝ} {a b : ℝ}

def loss (s : ℕ) (p : ℝ) := (1-p)-(1-p)^(s+2)
theorem loss_nn (hp : p ∈ unit) (s : ℕ) : 0 ≤ loss s p :=
  sub_nonneg.mpr (pow_le_of_le_one (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1) (by omega))

theorem gap_sum {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hp : p ∈ unit)
    (h : ∀ x ∈ unit, HasSum (fun i => f i x) (g x)) :
    HasSum (fun i => gap p (f i)) (gap p g) :=
  (((h 0 (by simp [unit])).mul_left (1-p)).add ((h 1 (by simp [unit])).mul_left p)).sub (h p hp)

def raw (i : Bool) (a b w x y : ℝ) :=
  let v := (model i a b).eval x y
  (logCost v+(1-v))/w

theorem as_double (i : Bool) (z : Scene State) :
    load i z = double z.2.1.2.val z.2.2.2.val
      (raw i z.1.1.2.val z.1.2.2.val ((priors i z.1).eval z.2.1.1.val z.2.2.1.val)) := by
  unfold load deltaPair showAt
  simp only [bill_gate]
  rfl

theorem dead (i : Bool) (z : Scene State)
    (h : (planes i z.1).a * (planes i z.1).d = (planes i z.1).b * (planes i z.1).c) :
    load i z = 0 := by
  rw [← (charges i z).2]
  have he (r : ℝ × ℝ) : amount i z r = 0 := by
    simp [amount,density,bend,h]
  simp [he]

theorem same_zero (z : Scene State) (hb : End.bit z.1.2.2.val) : load false z = 0 := by
  apply dead
  rcases hb with h|h <;> simp [planes,model,h]

theorem double_log (hp : p ∈ unit) (hq : q ∈ unit) (w : ℝ) :
    HasSum (fun s => coeff s * loss s p * loss s q / w) (double p q (raw true 1 1 w)) := by
  let f (s : ℕ) (x y : ℝ) := coeff s * ((1-x)*(1-y))^(s+2) / w
  have hh (x : ℝ) (hx : x ∈ unit) (y : ℝ) (hy : y ∈ unit) :
      HasSum (fun s => f s x y) (raw true 1 1 w x y) := by
    have hu := flip_unit hx
    have hv := flip_unit hy
    have hr : (1-x)*(1-y) ∈ unit :=
      ⟨mul_nonneg hu.1 hv.1,(mul_le_of_le_one_left hv.1 hu.2).trans hv.2⟩
    have he : (model true 1 1).eval x y = 1-(1-x)*(1-y) := by
      simp only [model,ite_true,Coeff.eval,plane]
      ring
    simp only [raw,he,sub_sub_cancel]
    exact (log_series hr).div_const w
  have h : HasSum (fun s => double p q (f s)) (double p q (raw true 1 1 w)) := by
    apply gap_sum (f := fun s y => gap p (fun x => f s x y)) hq
    intro y hy
    exact gap_sum (f := fun s x => f s x y) hp (fun x hx => hh x hx y hy)
  apply h.congr_fun
  intro s
  simp only [double,gap,f,mul_pow,sub_zero,sub_self,one_pow,zero_pow (by omega : s+2 ≠ 0),loss]
  ring

theorem opposite_series (z : Scene State) (ha : End.bit z.1.1.2.val) (hb : End.bit z.1.2.2.val) :
    HasSum (fun s => coeff s * loss s z.2.1.2.val * loss s z.2.2.2.val *
      (z.1.1.2.val * z.1.2.2.val) / ((priors true z.1).eval z.2.1.1.val z.2.2.1.val))
      (load true z) := by
  rcases ha with h|h
  · rw [dead true z (by simp [planes,model,h])]
    simp [h]
  rcases hb with k|k
  · rw [dead true z (by simp [planes,model,k])]
    simp [k]
  rw [as_double]
  simp only [h,k,mul_one]
  exact double_log z.2.1.2.property z.2.2.2.property _
end Response.SAT.Green
#print axioms Response.SAT.Green.opposite_series
