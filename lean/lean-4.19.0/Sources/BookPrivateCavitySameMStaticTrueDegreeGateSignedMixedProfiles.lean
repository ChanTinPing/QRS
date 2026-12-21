module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedDenomHigher
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFaceBounds
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_finite_sum_abs_add {T : Type*} (A : Finset T) (x y : T→ℝ) {X Y : ℝ}
    (hx : ∑ t∈A,|x t|≤X) (hy : ∑ t∈A,|y t|≤Y) :
    ∑ t∈A,|x t+y t|≤X+Y := by
  exact (sum_le_sum fun t _=>abs_add_le (x t) (y t)).trans (by rw [sum_add_distrib]; exact add_le_add hx hy)

theorem degree_gate_finite_mixed_denom_first {T : Type*} (A : Finset T)
    (Y : T→DegreeGateParameterJet) (a P M : ℝ) (hP : 0≤P)
    (hBase : ∀ t∈A,(Y t).v a≤1/2)
    (hOrd : ∀ t∈A,|(Y t).d a|≤P)
    (hMix : ∑ t∈A,|(Y t).d a|≤M) :
    ∑ t∈A,|degreeGateLogDenomD (Y t).v (Y t).d a|≤2*M :=
  (degree_gate_mixed_bounded_divisor A (fun t=>(Y t).d a) (fun t=>1-(Y t).v a) M P hP
    (fun t ht=>by linarith [hBase t ht]) hMix hOrd).1

theorem degree_gate_finite_mixed_denom_second {T : Type*} (A : Finset T)
    (Y : T→DegreeGateParameterJet) (a P₁ P₂ M₁ M₂ : ℝ) (hP₁ : 0≤P₁) (hP₂ : 0≤P₂)
    (hBase : ∀ t∈A,(Y t).v a≤1/2)
    (hOrd₁ : ∀ t∈A,|(Y t).d a|≤P₁) (hOrd₂ : ∀ t∈A,|(Y t).dd a|≤P₂)
    (hMix₁ : ∑ t∈A,|(Y t).d a|≤M₁) (hMix₂ : ∑ t∈A,|(Y t).dd a|≤M₂) :
    ∑ t∈A,|degreeGateLogDenomDD (Y t).v (Y t).d (Y t).dd a|≤2*M₂+4*P₁*M₁ := by
  let l := fun t=>(Y t).dd a/(1-(Y t).v a)
  let c := fun t=>degreeGateLogDenomDD (Y t).v (Y t).d (Y t).dd a-l t
  have hl : ∑ t∈A,|l t|≤2*M₂ :=
    (degree_gate_mixed_bounded_divisor A (fun t=>(Y t).dd a) (fun t=>1-(Y t).v a) M₂ P₂ hP₂
      (fun t ht=>by linarith [hBase t ht]) hMix₂ hOrd₂).1
  have hc := degree_gate_mixed_denom_second_correction A Y a M₁ P₁ hP₁ hBase hMix₁ hOrd₁
  have h := degree_gate_finite_sum_abs_add A l c hl hc
  simpa only [c,add_sub_cancel] using h

theorem degree_gate_finite_mixed_profile_five {T : Type*} (A : Finset T)
    (l r u v w : T→ℝ) (P Q : ℝ)
    (hl : ∑ t∈A,|l t|≤P) (hr : ∑ t∈A,|r t|≤P)
    (hu : ∑ t∈A,|u t|≤Q) (hv : ∑ t∈A,|v t|≤Q) (hw : ∑ t∈A,|w t|≤Q) :
    ∑ t∈A,|l t+r t+u t+v t+w t|≤2*P+3*Q :=
  (degree_gate_finite_sum_abs_add A _ w (degree_gate_finite_sum_abs_add A _ v
    (degree_gate_finite_sum_abs_add A _ u (degree_gate_finite_sum_abs_add A l r hl hr) hu) hv) hw).trans_eq (by ring)

theorem degree_gate_finite_mixed_profile_four {T : Type*} (A : Finset T)
    (l r u v : T→ℝ) (P Q : ℝ)
    (hl : ∑ t∈A,|l t|≤P) (hr : ∑ t∈A,|r t|≤P)
    (hu : ∑ t∈A,|u t|≤Q) (hv : ∑ t∈A,|v t|≤Q) :
    ∑ t∈A,|l t+r t+u t+v t|≤2*P+2*Q :=
  (degree_gate_finite_sum_abs_add A _ v
    (degree_gate_finite_sum_abs_add A _ u (degree_gate_finite_sum_abs_add A l r hl hr) hu) hv).trans_eq (by ring)

end
end JSP960.BookPrivateCavity
