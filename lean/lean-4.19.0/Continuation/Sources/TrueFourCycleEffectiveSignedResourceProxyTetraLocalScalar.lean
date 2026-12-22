module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Competitor-free terms cancel separately for the active/passive
half-brace and the two-active neutral half-brace. This is not an
assumption that the two rival winners are independent. -/
theorem effective_proxy_tetra_contrast_of_first_and_two_gates
    {a b c x xyz xy s t D u v Δ : ℝ}
    (hD : 0<D) (hu : 0≤u) (hv : 0≤v) 
    (hA : 0≤a ∧ a≤2*Real.exp (-u)) (hB : 0≤b ∧ b≤2*Real.exp (-v))
    (hC : 0≤c ∧ c≤2*Real.exp (-v))
    (hX : 0≤x ∧ x≤4*u/D) (hXY : 0≤xy ∧ xy≤8*u/D)
    (hST : 0≤s ∧ s≤4*v/D ∧ 0≤t ∧ t≤4*v/D)
    (hLin : |-xyz+x+xy|≤96*Real.exp u/D^2)
    (hNeu : |-Δ+s+t|≤64*Real.exp v/D^2) :
    |a*b*c*(-xyz+x+xy-x*xy)|≤(1024/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp (2*u) ∧
    |b*c*(-Δ+s+t-s*t)|≤320/D^2 := by
  have hX' : 0≤x*xy := mul_nonneg hX.1 hXY.1
  have hST' : 0≤s*t := mul_nonneg hST.1 hST.2.2.1
  have hQ (w : ℝ) (hw : 0≤w) : w^2≤Real.exp (2*w) := by
    have H := Real.add_one_le_exp w
    have Hw : w≤Real.exp w := by linarith
    have Hb := pow_le_pow_left₀ hw Hw 2
    simpa only [sq,←Real.exp_add,show w+w=2*w by ring] using Hb
  have hEx (w : ℝ) (hw : 0≤w) : Real.exp w≤Real.exp (2*w) :=
    Real.exp_le_exp.mpr (by linarith)
  constructor
  · rw [abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg hA.1 hB.1) hC.1)]
    have h12 : x*xy≤32*Real.exp (2*u)/D^2 := by
      refine (mul_le_mul hX.2 hXY.2 hXY.1 (by positivity)).trans ?_
      have h := mul_le_mul_of_nonneg_left (hQ u hu) (show 0≤(32:ℝ)/D^2 by positivity)
      convert h using 1 <;> ring
    have hBr : |-xyz+x+xy-x*xy|≤128*Real.exp (2*u)/D^2 := by
      have h := (abs_sub (-xyz+x+xy) (x*xy)).trans
        (add_le_add (hLin.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hEx u hu) (by norm_num)) (by positivity))) (show |x*xy|≤x*xy by rw [abs_of_nonneg hX']))
      exact (h.trans (add_le_add_right h12 _)).trans_eq (by ring)
    have hP : a*b*c≤(2*Real.exp (-u))*(2*Real.exp (-v))*(2*Real.exp (-v)) :=
      mul_le_mul (mul_le_mul hA.2 hB.2 hB.1 (by positivity)) hC.2 hC.1 (by positivity)
    exact (mul_le_mul hP hBr (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [abs_mul,abs_of_nonneg (mul_nonneg hB.1 hC.1)]
    have h12 : s*t≤16*Real.exp (2*v)/D^2 := by
      refine (mul_le_mul hST.2.1 hST.2.2.2 hST.2.2.1 (by positivity)).trans ?_
      have h := mul_le_mul_of_nonneg_left (hQ v hv) (show 0≤(16:ℝ)/D^2 by positivity)
      convert h using 1 <;> ring
    have hBr : |-Δ+s+t-s*t|≤80*Real.exp (2*v)/D^2 := by
      have h := (abs_sub (-Δ+s+t) (s*t)).trans
        (add_le_add (hNeu.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hEx v hv) (by norm_num)) (by positivity))) (show |s*t|≤s*t by rw [abs_of_nonneg hST']))
      exact (h.trans (add_le_add_right h12 _)).trans_eq (by ring)
    refine (mul_le_mul (mul_le_mul hB.2 hC.2 hC.1 (by positivity)) hBr (abs_nonneg _) (by positivity)).trans_eq ?_
    have H : Real.exp (2*v)*(Real.exp (-v))^2=1 := by
      rw [sq,←Real.exp_add,←Real.exp_add,show 2*v+(-v+ -v)=0 by ring,Real.exp_zero]
    calc
      _ = (320/D^2)*(Real.exp (2*v)*(Real.exp (-v))^2) := by ring
      _ = _ := by rw [H,mul_one]

#print axioms effective_proxy_tetra_contrast_of_first_and_two_gates
end
end JSP960.TrueFourCycle
