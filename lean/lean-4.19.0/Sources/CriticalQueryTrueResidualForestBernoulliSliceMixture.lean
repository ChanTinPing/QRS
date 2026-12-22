module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import CriticalQueryTrueResidualForestRelativeJanson
public import CriticalQueryTrueResidualForestSliceAzuma
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def forestPositiveSites (x : X→Bool) : Finset X := univ.filter (fun u=>x u=true)

def forestSiteSetEquiv : (X→Bool) ≃ Finset X where
  toFun := forestPositiveSites
  invFun := fun S u=>decide (u∈S)
  left_inv x := by funext u; cases h:x u <;> simp [forestPositiveSites,h]
  right_inv S := by ext u; simp [forestPositiveSites]

theorem forest_bit_site_mass (q : ℝ) (hp : 0≤q) (hq : q≤1) (x : X→Bool) :
    (bitField q hp hq).mass x=q^(forestPositiveSites x).card*(1-q)^((Fintype.card X)-(forestPositiveSites x).card) := by
  let T := forestPositiveSites x
  have he (u : X) : u∈T ↔ x u=true := by simp [T,forestPositiveSites]
  change (∏ u,bernWeight q (x u))=q^T.card*(1-q)^(Fintype.card X-T.card)
  rw [←prod_mul_prod_compl T]
  calc
    _ = q^T.card*(1-q)^(Tᶜ.card) := by
      congr 1
      · rw [←prod_const]
        exact prod_congr rfl (fun u hu=>by simp [bernWeight,(he u).mp hu])
      · rw [←prod_const]
        apply prod_congr rfl
        intro u hu
        have hn : ¬x u=true := fun h=> (mem_compl.mp hu) ((he u).mpr h)
        simp [bernWeight,hn]
    _ = _ := by rw [card_compl]

def forestBinomialMass (N : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (N.choose k:ℝ)*q^k*(1-q)^(N-k)

theorem forest_bitfield_mean_card_mixture (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (f : Finset X→ℝ) :
    pathMean (bitField q hp hq) (fun x=>f (forestPositiveSites x)) =
      ∑ k∈range (Fintype.card X+1),
        forestBinomialMass (Fintype.card X) q k * sliceMean (univ : Finset X) k f := by
  unfold pathMean
  have he : (∑ x : X→Bool,(bitField q hp hq).mass x*f (forestPositiveSites x)) =
        ∑ S : Finset X,(q^S.card*(1-q)^(Fintype.card X-S.card))*f S := by
    refine Fintype.sum_equiv forestSiteSetEquiv _ _ ?_
    intro x
    exact congrArg (fun z=>z*f (forestPositiveSites x)) (forest_bit_site_mass q hp hq x)
  rw [he,←show (univ : Finset X).powerset=(univ : Finset (Finset X)) by ext S; simp,sum_powerset,card_univ]
  apply sum_congr rfl
  intro k hk
  unfold sliceMean forestBinomialMass
  have hC : 0<(Fintype.card X).choose k := Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have he' : (∑ S∈(univ:Finset X).powersetCard k,(q^S.card*(1-q)^(Fintype.card X-S.card))*f S)=
      (q^k*(1-q)^(Fintype.card X-k))*(∑ S∈(univ:Finset X).powersetCard k,f S) := by
    rw [mul_sum]
    exact sum_congr rfl (fun S hS=>by rw [(mem_powersetCard.mp hS).2])
  rw [he',card_powersetCard,card_univ]
  field_simp [show ((Fintype.card X).choose k : ℝ) ≠ 0 by exact_mod_cast hC.ne']

#print axioms forest_bitfield_mean_card_mixture
end
end JSP960.CriticalQuery.FixedSample
