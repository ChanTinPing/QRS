module

public import Response.SATSign.FaceHighCorrection
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

namespace Response.SATSign
open Finset Set MeasureTheory Filter Topology

theorem warning_geometric_sum_bound {x : ℝ} (hx : 0≤x) (hx' : x<1) (n : ℕ) :
    (∑ j∈range n,x^j)≤1/(1-x) := by
  rw [geom_sum_eq hx'.ne]
  have D : 0<1-x := sub_pos.2 hx'
  rw [show (x^n-1)/(x-1)=(1-x^n)/(1-x) by
    rw [show x-1=-(1-x) by ring,div_neg,← neg_div]
    congr 1
    ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hx _)) D.le

theorem warning_mul_mem {x y : ℝ} (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    (1-x)*(1-y)∈Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.2),
   (mul_le_of_le_one_right (sub_nonneg.2 hx.2) (by linarith only [hy.1])).trans (by linarith only [hx.1])⟩

theorem warning_mul_lt {x y : ℝ} (_hx : x∈Icc (0:ℝ) 1) (_hy : y∈Icc (0:ℝ) 1)
    (hxy : 0<x+y-x*y) : (1-x)*(1-y)<1 := by nlinarith only [hxy]

theorem warning_surv_sum_pos {x y : ℝ} (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (hx0 : 0<x ∨ 0<y) : 0<x+y-x*y := by
  rcases hx0 with h | h
  · nlinarith only [h,mul_nonneg hy.1 (sub_nonneg.2 hx.2)]
  · nlinarith only [h,mul_nonneg hx.1 (sub_nonneg.2 hy.2)]

/-- The weighted, actual posterior variance on one coupled pair of rows.
The zero total survival puts zero mass on that marked history; the Lean
totalized division convention is exactly the same there. -/
noncomputable def highWarning_pairBudget (A D a b : ℝ) : ℝ :=
  A*D*(1-A)/((a+b-a*b)*(A+D-A*D))

/-- Two positive geometric factors prove each finite rectangular budget
without ever dividing by a zero posterior survival. -/
theorem highWarning_pairGeom {A D a b : ℝ}
    (hA : A∈Icc (0:ℝ) 1) (hD : D∈Icc (0:ℝ) 1)
    (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) (ha0 : 0<a)
    (J N : ℕ) :
    (∑ t∈range N,∑ j∈range J,
      (A*(1-A)^(j+1)*(1-a)^t)*(D*(1-D)^j*(1-b)^t))≤highWarning_pairBudget A D a b := by
  by_cases hzA : A=0
  · simp [hzA,highWarning_pairBudget]
  by_cases hzD : D=0
  · simp [hzD,highWarning_pairBudget]
  have hW := warning_surv_sum_pos hA hD (.inl (lt_of_le_of_ne hA.1 (Ne.symm hzA)))
  have hw := warning_surv_sum_pos ha hb (.inl ha0)
  let r := (1-A)*(1-D)
  let s := (1-a)*(1-b)
  have hr := (warning_mul_mem hA hD).1
  have hs := (warning_mul_mem ha hb).1
  have hrB := warning_geometric_sum_bound hr (warning_mul_lt hA hD hW) J
  have hsB := warning_geometric_sum_bound hs (warning_mul_lt ha hb hw) N
  have hPren : 0≤A*D*(1-A) := mul_nonneg (mul_nonneg hA.1 hD.1) (sub_nonneg.2 hA.2)
  have hrS : 0≤∑ j∈range J,r^j := Finset.sum_nonneg fun j _=>pow_nonneg hr j
  have hsS : 0≤∑ t∈range N,s^t := Finset.sum_nonneg fun t _=>pow_nonneg hs t
  have h1r : 0≤1/(1-r) := div_nonneg zero_le_one (by dsimp [r]; nlinarith only [hW.le])
  have h1s : 0≤1/(1-s) := div_nonneg zero_le_one (by dsimp [s]; nlinarith only [hw.le])
  have he : (∑ t∈range N,∑ j∈range J,
      (A*(1-A)^(j+1)*(1-a)^t)*(D*(1-D)^j*(1-b)^t)) =
      A*D*(1-A)*((∑ j∈range J,r^j)*(∑ t∈range N,s^t)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [r,s,mul_pow,pow_succ _ j]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hrB hsB hsS h1r) hPren).trans ?_
  apply le_of_eq
  unfold highWarning_pairBudget
  have hR : 1-(1-A)*(1-D)=A+D-A*D := by ring
  have hS : 1-(1-a)*(1-b)=a+b-a*b := by ring
  rw [hR,hS]
  field_simp [hW.ne',hw.ne']

/-- The finite reference-row kernel is dominated by the scalar rational
kernel. It is bounded by one after using calibrated prior survivals. -/
theorem highWarning_referenceGeom {A D a b : ℝ} (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1)
    (ha0 : 0<a) (hA : 0≤A) (hD : 0≤D) (n : ℕ) :
    (∑ t∈range n,(A*(1-a)^t)*(D*(1-b)^t))≤A*D/(a+b-a*b) := by
  have hw := warning_surv_sum_pos ha hb (.inl ha0)
  let s := (1-a)*(1-b)
  have hS := warning_geometric_sum_bound (warning_mul_mem ha hb).1 (warning_mul_lt ha hb hw) n
  have he : (∑ t∈range n,(A*(1-a)^t)*(D*(1-b)^t))=A*D*(∑ t∈range n,s^t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _=>by simp only [s,mul_pow]; ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left hS (mul_nonneg hA hD)).trans ?_
  have hse : 1-(1-a)*(1-b)=a+b-a*b := by ring
  simp only [hse,div_eq_mul_inv,one_mul]
  exact le_rfl

end Response.SATSign
