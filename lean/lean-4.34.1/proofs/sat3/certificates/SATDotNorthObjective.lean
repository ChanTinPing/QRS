module

public import SATDotNorthCalc
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FunProp
@[expose] public section

/-! Finite certificates for the real North bounded objective. The verifier
receives a quadratic form and outward witnesses, not an optimizer. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Set Finset Real

variable {I : Type} [Fintype I]

def form (A : I→I→ℝ) (x : I→ℝ) : ℝ := ∑ i, ∑ j, A i j*x i*x j

variable {I : Type} [Fintype I]

theorem weighted_radius_remainder (A : I → I → ℝ) (D d δ : I → ℝ)
    (hA : ∀ i j, A i j = A j i) (hd : ∀ i, 0≤d i) (hx : ∀ i, |δ i| ≤d i) :
    form A δ - (∑ i, D i*(δ i)^2) ≤
      ∑ i, d i * max 0 ((∑ j, |A i j| *d j)-D i*d i) := by
  let t (i : I) := δ i / d i
  have hq (i : I) : d i * t i=δ i := by
    by_cases h : d i=0
    · have hz : δ i=0 := abs_eq_zero.mp (le_antisymm ((hx i).trans_eq h) (abs_nonneg _))
      simp [h,hz]
    · unfold t
      rw [mul_comm,div_mul_cancel₀ _ h]
  have ht (i : I) : |t i| ≤1 := by
    by_cases h : d i=0
    · simp [t,h]
    unfold t
    rw [abs_div,abs_of_nonneg (hd i)]
    exact (div_le_one (lt_of_le_of_ne (hd i) (Ne.symm h))).mpr (hx i)
  have hs (i : I) : (t i)^2≤1 := by
    have e := pow_le_pow_left₀ (abs_nonneg (t i)) (ht i) 2
    simpa only [sq_abs,one_pow] using e
  let B (i j : I) := |A i j| *d i*d j
  have hB (i j : I) : B i j = B j i := by unfold B; rw [hA i j]; ring
  have hp (i j : I) :
      2*(A i j * δ i * δ j) ≤ B i j*(t i)^2+B i j*(t j)^2 := by
    have h₀ : (A i j)*(t i*t j) ≤ |A i j| *(|t i| *|t j|) := by
      rw [← abs_mul (t i) (t j),← abs_mul]
      exact le_abs_self _
    have h₁ : 2*(|t i| *|t j|) ≤ (t i)^2+(t j)^2 := by
      nlinarith only [sq_nonneg (|t i|-|t j|), sq_abs (t i),sq_abs (t j)]
    rw [← hq i,← hq j]
    unfold B
    nlinarith only [mul_le_mul_of_nonneg_left h₀ (mul_nonneg (hd i) (hd j)),
      mul_le_mul_of_nonneg_left h₁
        (mul_nonneg (mul_nonneg (abs_nonneg (A i j)) (hd i)) (hd j))]
  have hP := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hp i j
  have he : (∑ i, ∑ j, B i j*(t j)^2) = ∑ i, ∑ j, B i j*(t i)^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hB]
  have hS : form A δ ≤ ∑ i, d i*(t i)^2*(∑ j, |A i j| *d j) := by
    simp only [← mul_sum, sum_add_distrib] at hP
    rw [he] at hP
    have hR : (∑ i, ∑ j,B i j*(t i)^2) =
        ∑ i,d i*(t i)^2*(∑ j, |A i j| *d j) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      unfold B
      ring
    rw [hR] at hP
    unfold form
    linarith only [hP]
  refine (sub_le_sub_right hS _).trans ?_
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  let c := (∑ j, |A i j| *d j)-D i*d i
  have he : d i*(t i)^2*(∑ j, |A i j| *d j)-D i*(δ i)^2 =
      d i*((t i)^2*c) := by
    rw [← hq i]
    unfold c
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (hd i)
  change (t i)^2*c≤max 0 c
  by_cases h : 0≤c
  · exact (mul_le_of_le_one_left h (hs i)).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge h)).trans (le_max_left _ _)

theorem radius_taylor_upper (A : I → I → ℝ) (D d δ g : I → ℝ)
    (hA : ∀ i j, A i j=A j i) (hd : ∀ i, 0≤d i) (hx : ∀ i, |δ i| ≤d i) :
    (∑ i,g i*δ i) + form A δ - (∑ i,D i*(δ i)^2) ≤
      (∑ i, |g i| *d i) + ∑ i, d i*max 0 ((∑ j, |A i j| *d j)-D i*d i) := by
  have h := weighted_radius_remainder A D d δ hA hd hx
  have hL : (∑ i,g i*δ i) ≤ ∑ i, |g i| *d i :=
    sum_le_sum fun i _ => (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hx i)
  linarith only [h,hL]

#print axioms weighted_radius_remainder
#print axioms radius_taylor_upper


def grad (A : I→I→ℝ) (price x : I→ℝ) (i : I) : ℝ := 2*(∑ j,A i j*x j)-price i

def score (A : I→I→ℝ) (price weight n : I→ℝ) (r K : ℝ) (x : I→ℝ) : ℝ :=
  form A x - (∑ i,price i*x i) - (∑ i,weight i*yLoss r (n i) (x i)) + K

theorem form_translate (A : I→I→ℝ) (hA : ∀ i j,A i j=A j i) (x t : I→ℝ) :
    form A (x+t) = form A x + (∑ i,2*(∑ j,A i j*x j)*t i) + form A t := by
  have hComm : (∑ i,∑ j,A i j*x i*t j)=(∑ i,∑ j,A i j*t i*x j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hA j i]
    ring
  have h := calc
    form A (x+t) = ∑ i,∑ j,(A i j*x i*x j+A i j*x i*t j+A i j*t i*x j+A i j*t i*t j) := by
      unfold form
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp only [Pi.add_apply]
      ring
    _ = form A x+(∑ i,∑ j,A i j*x i*t j)+(∑ i,∑ j,A i j*t i*x j)+form A t := by
      simp only [form,sum_add_distrib]
  rw [h,hComm]
  have hE : (∑ i,2*(∑ j,A i j*x j)*t i)=2*(∑ i,∑ j,A i j*t i*x j) := by
    simp only [mul_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hE]
  ring

theorem score_translate (A : I→I→ℝ) (p w n : I→ℝ) (r K : ℝ)
    (hA : ∀ i j,A i j=A j i) (x t : I→ℝ) :
    score A p w n r K (x+t) =
      score A p w n r K x + (∑ i,grad A p x i*t i) + form A t -
        ∑ i,w i*(yLoss r (n i) (x i+t i)-yLoss r (n i) (x i)) := by
  unfold score grad
  rw [form_translate _ hA]
  simp only [Pi.add_apply,mul_add,mul_sub,sub_mul,sum_add_distrib,sum_sub_distrib]
  ring

theorem grad_on_radius (A : I→I→ℝ) (p c x rad : I→ℝ) (i : I)
    (hr : ∀ j, |x j-c j|≤rad j) :
    grad A p x i∈Icc
      (grad A p c i-2*(∑ j,|A i j| *rad j))
      (grad A p c i+2*(∑ j,|A i j| *rad j)) := by
  have hB (j : I) : |A i j*(x j-c j)|≤|A i j| *rad j := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
  have h₀ := sum_le_sum (s:=univ) fun j _ =>
    (neg_le_neg (hB j)).trans (neg_abs_le _)
  have h₁ := sum_le_sum (s:=univ) fun j _ => (le_abs_self _).trans (hB j)
  simp only [Finset.sum_neg_distrib,mul_sub,sum_sub_distrib] at h₀ h₁
  unfold grad
  exact ⟨by linarith only [h₀],by linarith only [h₁]⟩

/-- Apply the already verified weighted-radius quadratic remainder after
a separate real scalar interval remainder certificate at each coordinate. -/
theorem score_radius_upper (A : I→I→ℝ) (p w n : I→ℝ) (r K : ℝ)
    (hA : ∀ i j,A i j=A j i) (c x rad D : I→ℝ)
    (hw : ∀ i,0≤w i) (hrad : ∀ i,0≤rad i) (hx : ∀ i,|x i-c i|≤rad i)
    (hLoss : ∀ i, yLoss r (n i) (c i) +
      lossSlope r (√((n i)^2+c i)) (n i)*(x i-c i) + D i*(x i-c i)^2≤
      yLoss r (n i) (x i)) :
    score A p w n r K x ≤ score A p w n r K c +
      (∑ i,|grad A p c i-w i*lossSlope r (√((n i)^2+c i)) (n i)| *rad i) +
      ∑ i,rad i*max 0 ((∑ j,|A i j| *rad j)-w i*D i*rad i) := by
  let d : I→ℝ := fun i=>x i-c i
  have he : c+d=x := by ext i; simp only [Pi.add_apply,d]; ring
  have ht := score_translate A p w n r K hA c d
  rw [he] at ht
  have hL : (∑ i,w i*(lossSlope r (√((n i)^2+c i)) (n i)*d i+D i*(d i)^2))≤
      ∑ i,w i*(yLoss r (n i) (x i)-yLoss r (n i) (c i)) := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by unfold d; linarith only [hLoss i]) (hw i)
  have hT : (∑ i,w i*(yLoss r (n i) (c i+d i)-yLoss r (n i) (c i))) =
      ∑ i,w i*(yLoss r (n i) (x i)-yLoss r (n i) (c i)) := by
    have E (i : I) : c i+d i=x i := congrFun he i
    simp only [E]
  rw [hT] at ht
  have hR := radius_taylor_upper A (fun i=>w i*D i) rad d
    (fun i=>grad A p c i-w i*lossSlope r (√((n i)^2+c i)) (n i)) hA hrad hx
  simp only [sub_mul,mul_add,←mul_assoc,sum_sub_distrib,sum_add_distrib] at hL hR
  linarith only [ht,hL,hR]

#print axioms form_translate
#print axioms grad_on_radius
#print axioms score_radius_upper
end Response.SATSign.Middle.NorthFinite
