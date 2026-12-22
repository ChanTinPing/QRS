module

public import CriticalQueryOrderedLiftPathTV
@[expose] public section

/-! Explicit reference offspring conditioning: the cap costs at
most twice the rejected probability in squared Hellinger, and the
normalized reference truly has support on small compatible counts. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {X : Type*} [Fintype X]

def conditionalEventLaw (P : FiniteLaw X) (e : X→Prop) [DecidablePred e]
    (he : 0<probability P e) : FiniteLaw X where
  mass x := if e x then P.mass x/probability P e else 0
  nonneg x := by
    split
    · exact div_nonneg (P.nonneg x) he.le
    · exact le_rfl
  total := by
    rw [←sum_filter,←sum_div]
    have h : (∑ a∈univ.filter e,P.mass a)=probability P e := by
      unfold probability
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : e x <;> simp [hx]
    rw [h,div_self he.ne']

theorem conditional_event_support (P : FiniteLaw X) (e : X→Prop) [DecidablePred e]
    (he : 0<probability P e) (x : X)
    (hx : 0<(conditionalEventLaw P e he).mass x) : e x := by
  by_contra h
  simp [conditionalEventLaw,h] at hx

theorem hsq_conditioning_event_le (P : FiniteLaw X) (e : X→Prop) [DecidablePred e]
    (he : 0<probability P e) :
    hsq P (conditionalEventLaw P e he)≤2*(1-probability P e) := by
  classical
  let t := probability P e
  have ht : 0<t := he
  have htE : t=∑ a∈univ.filter e,P.mass a := by
    unfold t probability
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : e x <;> simp [hx]
  have ht1 : t≤1 := by
    rw [htE,←P.total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _=>P.nonneg x)
  have hRoot : √t≠0 := (Real.sqrt_pos.2 ht).ne'
  have hAff : aff P (conditionalEventLaw P e he)=√t := by
    unfold aff
    have hTerm (x : X) : √(P.mass x)*√((conditionalEventLaw P e he).mass x)=
        if e x then P.mass x/√t else 0 := by
      by_cases h : e x
      · simp only [conditionalEventLaw,ite_eq_left h]
        change √(P.mass x)*√(P.mass x/t)=P.mass x/√t
        rw [Real.sqrt_div (P.nonneg x),←mul_div_assoc,←sq,Real.sq_sqrt (P.nonneg x)]
      · simp [conditionalEventLaw,h]
    simp only [hTerm,←sum_filter,←sum_div]
    rw [←htE]
    apply (div_eq_iff hRoot).mpr
    rw [←sq,Real.sq_sqrt ht.le]
  rw [hsq_aff,hAff]
  have hs : t≤√t := by
    have hSq := Real.sq_sqrt ht.le
    have h0 : √t≤1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht1
    nlinarith [mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr h0)]
  change 2-2*√t≤2*(1-t)
  linarith

theorem hsq_to_conditioned_reference (P Q : FiniteLaw X) (e : X→Prop) [DecidablePred e]
    (he : 0<probability Q e) (b : ℝ) (hb : hsq P Q≤b) :
    hsq P (conditionalEventLaw Q e he)≤2*b+4*(1-probability Q e) := by
  exact (hsq_triangle_sq _ Q _).trans (by
    linarith [hsq_conditioning_event_le Q e he])

#print axioms hsq_to_conditioned_reference
end
end JSP960.CriticalQuery.Predictable

