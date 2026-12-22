module

public import CriticalQueryDeepParentRoots
@[expose] public section

/-! A genuine three-role query is cheap once one marked role has a
uniform-density upper bound within the dominating product. Coincident
labels in that dominating product are never charged as genuine triples. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem triple_codegree_sum_over_isolated_role
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (hxy : x≠y)
    (D B : ℝ) (hD : 0≤D) (hDeg : ∀ z,degreeReal G z≤D)
    (hB : codegreeOff G x y≤B) :
    (∑ z,(tripleCodegree G x y z:ℝ))≤D*B := by
  let F := neighbors G x∩neighbors G y
  have hCard : (F.card:ℝ)≤B := by
    have he : hostHits G x (neighbors G y)=F := by
      ext z
      unfold F neighbors
      simp only [hostHits,mem_filter,mem_univ,true_and,mem_inter]
      tauto
    simpa only [codegreeOff,ite_eq_right hxy,he] using hB
  have hNat (z : V) : tripleCodegree G x y z=(hostHits G z F).card := by
    unfold tripleCodegree
    have he : hostHits G z F=F∩neighbors G z := by
      ext v
      simp only [hostHits,neighbors,mem_filter,mem_univ,true_and,mem_inter]
    rw [he]
  have hSum : (∑ z,(tripleCodegree G x y z:ℝ))=∑ w∈F,degreeReal G w := by
    simp only [hNat,degreeReal,neighbors,←Nat.cast_sum]
    exact_mod_cast twoStep_incidence G univ F
  rw [hSum]
  exact (sum_le_sum (s:=F) (fun z _=>hDeg z)).trans
    (by rw [sum_const,nsmul_eq_mul,mul_comm]; exact mul_le_mul_of_nonneg_left hCard hD)

theorem isolated_role_triple_annealed
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : FiniteLaw ((V×V)×V)) (Q : FiniteLaw (V×V))
    (D B ρ : ℝ) (hD : 0≤D) (hB : 0≤B) (hρ : 0≤ρ)
    (hDeg : ∀ z,degreeReal G z≤D)
    (hCode : ∀ x y,x≠y→codegreeOff G x y≤B)
    (hNo : ∀ x z,P.mass ((x,x),z)=0)
    (hDom : ∀ x y z,x≠y→P.mass ((x,y),z)≤ρ*Q.mass (x,y)) :
    pathMean P (fun a=>(tripleCodegree G a.1.1 a.1.2 a.2:ℝ))≤ρ*D*B := by
  classical
  unfold pathMean
  rw [Fintype.sum_prod_type]
  have hPair (a : V×V) :
      (∑ z,P.mass (a,z)*(tripleCodegree G a.1 a.2 z:ℝ))≤(ρ*Q.mass a)*(D*B) := by
    have hq : 0≤ρ*Q.mass a := mul_nonneg hρ (Q.nonneg _)
    by_cases h : a.1=a.2
    · have hh : ∀ z,P.mass (a,z)=0 := by intro z; rw [show a=(a.2,a.2) from Prod.ext h rfl]; exact hNo _ _
      simp only [hh,zero_mul,sum_const_zero]
      positivity
    · apply (sum_le_sum (fun z _=>mul_le_mul_of_nonneg_right (hDom a.1 a.2 z h) (Nat.cast_nonneg _))).trans
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (triple_codegree_sum_over_isolated_role G a.1 a.2 h D B hD hDeg (hCode _ _ h)) hq
  apply (sum_le_sum (fun a _=>hPair a)).trans_eq
  have h (a : V×V) : (ρ*Q.mass a)*(D*B)=(ρ*(D*B))*Q.mass a := by ring
  simp only [h,←mul_sum,Q.total,mul_one]
  ring

#print axioms isolated_role_triple_annealed
end
end JSP960.CriticalQuery.FixedSample
