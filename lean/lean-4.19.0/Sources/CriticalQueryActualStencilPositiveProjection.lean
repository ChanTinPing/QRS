module

public import CriticalQueryActualReducedStencilAtom
public import CriticalQueryTwoIsolatedRoleProduct
@[expose] public section

/-! A positive upper bound on exact retained-label assignments survives
projection to the actual old/surplus roles. Normalized labelled trees
of different pieces can then be integrated separately. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {V I X Y U : Type*} [Fintype V] [Fintype I] [Fintype X] [Fintype Y] [Fintype U]

omit [Fintype V] [Fintype I] [Fintype U] in
theorem positive_domination_after_map [DecidableEq Y]
    (P Q : FiniteLaw X) (f : X→Y) (c : ℝ)
    (h : ∀ x,P.mass x≤c*Q.mass x) (y : Y) :
    (mapLaw P f).mass y≤c*(mapLaw Q f).mass y := by
  change (∑ x,if f x=y then P.mass x else 0)≤c*(∑ x,if f x=y then Q.mass x else 0)
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : f x=y
  · simp only [ite_eq_left hx,h x]
  · simp only [ite_eq_right hx,mul_zero,le_refl]

omit [Fintype Y] [Fintype U] in
theorem map_assignment_mass_equals_event [DecidableEq I] [DecidableEq V]
    (P : FiniteLaw X) (f : X→I→V) (z : I→V) :
    (mapLaw P f).mass z=probability P (fun x=>∀ i,f x i=z i) := by
  classical
  change (∑ x,if f x=z then P.mass x else 0)=_
  unfold probability
  apply sum_congr rfl
  intro x _
  by_cases hx : ∀ i,f x i=z i
  · have hEq : f x=z := funext hx
    simp [hx,hEq]
  · have hNe : f x≠z := fun h=>hx (congrFun h)
    simp [hx,hNe]

omit [Fintype I] [Fintype U] in
theorem independent_pair_projection_retains_product [DecidableEq Y] [DecidableEq V]
    (P : FiniteLaw X) (Q : FiniteLaw V)
    (f : X→Y) (g : V→V) :
    mapLaw (independentPair P Q) (fun z=>(f z.1,g z.2))=
      independentPair (mapLaw P f) (mapLaw Q g) := by
  classical
  apply eqLaw_of_mass
  funext z
  change (∑ x : X×V,if (f x.1,g x.2)=z then P.mass x.1*Q.mass x.2 else 0)=
    (∑ x,if f x=z.1 then P.mass x else 0)*(∑ v,if g v=z.2 then Q.mass v else 0)
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases hx : f x=z.1 <;> by_cases hv : g v=z.2 <;> simp [Prod.ext_iff,hx,hv]

omit [Fintype I] [Fintype Y] in
theorem actual_positive_two_isolated_roles_charged
    (P : FiniteLaw (X×V×U)) (Q : FiniteLaw X)
    (R : FiniteLaw V) (S : FiniteLaw U)
    (f : X→V→U→ℝ) (g : X→V→ℝ) (c r s M N : ℝ)
    (hc : 0≤c) (hr : 0≤r) (hs : 0≤s) (hM : 0≤M)
    (hR : ∀ v,R.mass v≤r) (hS : ∀ u,S.mass u≤s)
    (hf : ∀ x v u,0≤f x v u) (hg : ∀ x v,0≤g x v)
    (hP : ∀ x v u,P.mass (x,v,u)≤c*Q.mass x*R.mass v*S.mass u)
    (hF : ∀ x v,(∑ u,f x v u)≤M) (hG : ∀ x,(∑ v,g x v)≤N) :
    pathMean P (fun z=>f z.1 z.2.1 z.2.2*g z.1 z.2.1)≤(c*r*s)*M*N := by
  apply two_isolated_role_product_upper P Q f g (c*r*s) M N (by positivity) hM hf hg _ hF hG
  intro x v u
  apply (hP x v u).trans
  have h := mul_le_mul (hR v) (hS u) (S.nonneg u) hr
  have H := mul_le_mul_of_nonneg_left h (mul_nonneg hc (Q.nonneg x))
  exact H.trans_eq (by ring) |> fun hh=> (show c*Q.mass x*R.mass v*S.mass u=c*Q.mass x*(R.mass v*S.mass u) by ring) ▸ hh

#print axioms actual_positive_two_isolated_roles_charged
end
end JSP960.CriticalQuery.Predictable
