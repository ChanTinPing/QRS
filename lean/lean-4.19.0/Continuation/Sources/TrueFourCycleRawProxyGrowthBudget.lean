module

-- Unverified source: scalar constituents of the actual-to-proxy bound.
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! True-to-proxy, rather than proxy-to-private. The gate denominator
comes from the bounded reference solution. The true gate factor only
uses its intrinsic zero-to-one bound. -/
namespace JSP960.TrueFourCycle
noncomputable section

theorem raw_proxy_gate_slot_abs {G Δ e J L V b E B : ℝ}
    (hJ : J≤1/2) (hJabs : |J|≤b) (hL : |L|≤1) (he : |e|≤E) (hV : |V|≤B)
    (hEq : (1-J)*G=e+J*Δ+L*V) :
    |G| ≤ 2*E+2*b*|Δ|+2*B := by
  have hJ0 : 0≤1-J := by linarith only [hJ]
  have h : (1/2:ℝ)*|G| ≤ (E+b*|Δ|)+B := by
    calc
      _ ≤ (1-J)*|G| := mul_le_mul_of_nonneg_right (by linarith only [hJ]) (abs_nonneg _)
      _ = |(1-J)*G| := by rw [abs_mul,abs_of_nonneg hJ0]
      _ = |e+J*Δ+L*V| := congrArg abs hEq
      _ ≤ (|e|+|J| * |Δ|)+|L| * |V| := by
        have hs := abs_add_le (e+J*Δ) (L*V)
        rw [abs_mul L V] at hs
        have heJ : |e+J*Δ|≤|e|+|J| * |Δ| := by
          simpa only [abs_mul] using abs_add_le e (J*Δ)
        exact hs.trans (add_le_add_left heJ _)
      _ ≤ _ := add_le_add (add_le_add he (mul_le_mul_of_nonneg_right hJabs (abs_nonneg _)))
        ((mul_le_mul_of_nonneg_right hL (abs_nonneg _)).trans (by simpa only [one_mul] using hV))
  linarith only [h]

/-- After the two weighted history estimates (ordinary full triangle
rows and frozen acceptance-probability rows), a single scalar hazard
suffices. q is Q², X is the raw L1 error, I its running primitive, and
F is the primitive of the true mixed-source discrepancy. -/
theorem raw_proxy_true_to_ref_growth_scalar {D q b X I E F E₀ W W₁ Xd : ℝ}
    (hq : q∈Set.Icc (0:ℝ) 1) (hD : 0≤D) (hb : b≤1)
    (hX : 0≤X) (hI : 0≤I) (hE : 0≤E) (hF : 0≤F)
    (hAll : W≤2*E+20*b*D*X+5000*F+80000*D*I)
    (hOne : W₁≤2*E+10*b*X+5000*F+40000*I)
    (hDeriv : Xd≤(8*D*q+11)*X+21*q*W+15*W₁+E₀) :
    Xd+X≤2000000*(D*q+1)*(X+I)+72*E+180000*F+E₀ := by
  have haz : 0≤D*q := mul_nonneg hD hq.1
  have bdx : b*(D*q*X)≤1*(D*q*X) := mul_le_mul_of_nonneg_right hb (mul_nonneg haz hX)
  have bx : b*X≤1*X := mul_le_mul_of_nonneg_right hb hX
  have qe : q*E≤1*E := mul_le_mul_of_nonneg_right hq.2 hE
  have qf : q*F≤1*F := mul_le_mul_of_nonneg_right hq.2 hF
  have hAll' := mul_le_mul_of_nonneg_left hAll (mul_nonneg (by norm_num : (0:ℝ)≤21) hq.1)
  have hOne' := mul_le_mul_of_nonneg_left hOne (show (0:ℝ)≤15 by norm_num)
  have hW : Xd+X ≤ (428*D*q+162)*X+(1680000*D*q+600000)*I+
      72*E+180000*F+E₀ := by
    nlinarith only [hAll',hOne',hDeriv,bdx,bx,qe,qf]
  refine hW.trans ?_
  have hA := mul_nonneg haz hX
  have hB := mul_nonneg haz hI
  nlinarith only [hA,hB,hX,hI]

#print axioms raw_proxy_true_to_ref_growth_scalar
end
end JSP960.TrueFourCycle
