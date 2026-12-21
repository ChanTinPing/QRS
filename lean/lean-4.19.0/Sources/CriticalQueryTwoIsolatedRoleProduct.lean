module

public import CriticalQueryOldTripleStencilRoles
@[expose] public section

/-! A first isolated mark belongs to only one of the two triple
factors; the second may be the common parent. In that order a
positive joint domination pays the two one-role costs separately. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {X U V : Type*} [Fintype X] [Fintype U] [Fintype V]

theorem two_isolated_role_product_upper
    (P : FiniteLaw (X×V×U)) (Q : FiniteLaw X)
    (f : X→V→U→ℝ) (g : X→V→ℝ) (ρ M N : ℝ)
    (hρ : 0≤ρ) (hM : 0≤M)
    (hf : ∀ x v u,0≤f x v u) (hg : ∀ x v,0≤g x v)
    (hP : ∀ x v u,P.mass (x,v,u)≤ρ*Q.mass x)
    (hF : ∀ x v,(∑ u, f x v u)≤M)
    (hG : ∀ x,(∑ v, g x v)≤N) :
    pathMean P (fun z=>f z.1 z.2.1 z.2.2 * g z.1 z.2.1)≤ρ*M*N := by
  unfold pathMean
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hfib (x : X) (v : V) :
      (∑ u,P.mass (x,v,u)*(f x v u*g x v))≤ρ*Q.mass x*M*g x v := by
    apply (sum_le_sum (fun u _=>mul_le_mul_of_nonneg_right (hP x v u) (mul_nonneg (hf x v u) (hg x v)))).trans
    simp only [←mul_sum,←sum_mul]
    have h' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF x v) (mul_nonneg hρ (Q.nonneg x))) (hg x v)
    simpa only [mul_assoc] using h'
  have hx (x : X) :
      (∑ v,∑ u,P.mass (x,v,u)*(f x v u*g x v))≤ρ*Q.mass x*M*N := by
    apply (sum_le_sum (fun v _=>hfib x v)).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hG x) (mul_nonneg (mul_nonneg hρ (Q.nonneg x)) hM)
  apply (sum_le_sum (fun x _=>hx x)).trans_eq
  calc
    _=(∑ x,Q.mass x*(ρ*M*N)):=sum_congr rfl (fun _ _=>by ring)
    _=_:=by rw [←sum_mul,Q.total,one_mul]

#print axioms two_isolated_role_product_upper
end
end JSP960.CriticalQuery.Predictable

