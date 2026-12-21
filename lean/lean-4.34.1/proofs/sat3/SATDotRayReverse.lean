module

public import SATDotRayThin
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
open Finset MeasureTheory Filter
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SATSign.Schur (binMass binMass_nonneg waitMass waitMass_hasSum)
open Response.SAT.Reflection.Ray (shift_coeff)
set_option maxHeartbeats 1600000

theorem transpose {α β : Type} {F : α → β → ℝ} {y : α → ℝ} {z : β → ℝ} {s : ℝ}
    (hn : ∀ i j, 0 ≤ F i j) (ha : ∀ i, HasSum (F i) (y i)) (h : HasSum y s)
    (hb : ∀ j, HasSum (fun i => F i j) (z j)) :
    HasSum z s := by
  let G := fun p : α × β => F p.1 p.2
  have hg : Summable G := by
    refine (summable_prod_of_nonneg (fun p => hn p.1 p.2)).mpr ⟨fun i => (ha i).summable,?_⟩
    simpa only [G,fun i => (ha i).tsum_eq] using h.summable
  have he : HasSum G s := by
    rw [h.unique (hg.hasSum.prod_fiberwise ha)]
    exact hg.hasSum
  exact ((Equiv.prodComm β α).hasSum_iff.mpr he).prod_fiberwise hb

theorem product_sum {α β : Type} {a : α → ℝ} {b : β → ℝ} {s t : ℝ}
    (hn : ∀ i, 0 ≤ a i) (hm : ∀ j, 0 ≤ b j)
    (ha : HasSum a s) (hb : HasSum b t) :
    HasSum (fun p : α × β => a p.1*b p.2) (s*t) :=
  ha.mul hb (ha.summable.mul_of_nonneg hb.summable hn hm)

def den (L p : ℝ) := 1-L*(1-p)
def value (L p : ℝ) (s : ℕ) := (L*p/den L p)^s / den L p

variable {L p q : ℝ}

theorem geometric_bin (hL : 0 ≤ L ∧ L < 1) (hp : p ∈ Set.Icc (0:ℝ) 1) (s : ℕ) :
    HasSum (fun i => L^i * binMass p i s) (value L p s) := by
  have hd : 0 < den L p := by unfold den;nlinarith only [hL.2,mul_nonneg hL.1 hp.1]
  have hu : den L p ≤ 1 := sub_le_self _ (mul_nonneg hL.1 (sub_nonneg.mpr hp.2))
  have h := (waitMass_hasSum hd hu s).mul_left (value L p s)
  rw [mul_one] at h
  apply h.congr_fun
  intro i
  by_cases hi : i < s
  · simp [waitMass,binMass,Nat.choose_eq_zero_of_lt hi]
  rw [value,waitMass,binMass,binMass,show 1 - den L p = L*(1-p) by unfold den;ring,
    div_pow,mul_pow,mul_pow,show L^i=L^s*L^(i-s) by
      rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_not_lt hi)]]
  field_simp

def innerRead (L p : ℝ) (s : ℕ) :=
  Response.Observation.coeff s * (L*p)^2 * value L p s

theorem geometric_inner (hL : 0 ≤ L ∧ L < 1) (hp : p ∈ Set.Icc (0:ℝ) 1) (s : ℕ) :
    HasSum (fun i => Response.Observation.coeff i * L^(i+2) * binMass p (i+2) (s+2))
      (innerRead L p s) := by
  apply ((geometric_bin hL hp s).mul_left (Response.Observation.coeff s * (L*p)^2)).congr_fun
  intro i
  rw [mul_right_comm (Response.Observation.coeff i),shift_coeff,waitMass,pow_add]
  ring

def transition (L p q : ℝ) (o a : ℕ × ℕ) :=
  Response.Observation.coeff o.1 * L^(o.1+2+o.2) *
    (binMass p (o.1+2) (a.1+2)*binMass q o.2 a.2)

theorem full_column (hL : 0 ≤ L ∧ L < 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (a : ℕ × ℕ) :
    HasSum (fun i => transition L p q i a) (innerRead L p a.1 * value L q a.2) := by
  apply (product_sum (fun i => mul_nonneg
    (mul_nonneg (by unfold Response.Observation.coeff; positivity) (pow_nonneg hL.1 _))
    (binMass_nonneg hp.1 hp.2 _ _))
    (fun j => mul_nonneg (pow_nonneg hL.1 _) (binMass_nonneg hq.1 hq.2 _ _))
    (geometric_inner hL hp a.1) (geometric_bin hL hq a.2)).congr_fun
  intro o
  rw [transition,pow_add L (o.1+2)]
  ring

#print axioms full_column
end Response.SATSign.Middle.NorthFinite.Atom.Race
