module

public import CriticalQueryReferenceMarkedRates
public import CriticalQueryColorPoissonization
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def referenceCategorical (a : I→ℝ) (ha : ∀ i,0≤a i) (hA : (∑ i,a i)≤1) :
    FiniteLaw (Option I) where
  mass
    | none => 1-∑ i,a i
    | some i => a i
  nonneg z := by cases z with
    | none => exact sub_nonneg.mpr hA
    | some i => exact ha i
  total := by rw [Fintype.sum_option]; dsimp; ring

def referenceOneSite (W : ℕ) (z : Option I) (i : I) : Option (Fin (W+2)) :=
  some (if z=some i then 1 else 0)

omit [Fintype I] in
theorem referenceOneSite_injective (W : ℕ) : Function.Injective (referenceOneSite (I:=I) W) := by
  intro x y h
  by_contra hne
  cases x with
  | none =>
    cases y with
    | none => exact hne rfl
    | some i =>
      have hh := congrFun h i
      simp [referenceOneSite] at hh
  | some i =>
    have hh := congrFun h i
    have hyi : y≠some i := fun h' => hne h'.symm
    simp [referenceOneSite,hyi] at hh

theorem referenceOneSite_map_mass (a : I→ℝ) (ha : ∀ i,0≤a i) (hA : (∑ i,a i)≤1)
    (W : ℕ) (z : Option I) :
    (mapLaw (referenceCategorical a ha hA) (referenceOneSite W)).mass (referenceOneSite W z) =
      (referenceCategorical a ha hA).mass z := by
  change (∑ i,if referenceOneSite W i=referenceOneSite W z then (referenceCategorical a ha hA).mass i else 0)=_
  rw [Finset.sum_eq_single z]
  · simp
  · intro j _ hj
    exact if_neg (fun hh => hj (referenceOneSite_injective W hh))
  · simp

theorem referenceOneSite_poi_none (a : I→ℝ) (ha : ∀ i,0≤a i) (W : ℕ) :
    (poiColors a ha W).mass (referenceOneSite W none) = Real.exp (-(∑ i,a i)) := by
  change (∏ i,Poisson.mass (a i) 0)=_
  simp [Poisson.mass,←Real.exp_sum,sum_neg_distrib]

theorem referenceOneSite_poi_tag (a : I→ℝ) (ha : ∀ i,0≤a i) (W : ℕ) (j : I) :
    (poiColors a ha W).mass (referenceOneSite W (some j)) = a j*Real.exp (-(∑ i,a i)) := by
  change (∏ i,Poisson.mass (a i) ((if some j=some i then (1:Fin (W+2)) else 0).val))=_
  have h (i : I) : Poisson.mass (a i) ((if some j=some i then (1:Fin (W+2)) else 0).val) =
      Real.exp (-a i)*(if i=j then a j else 1) := by
    by_cases hh : i=j
    · subst i
      simp [Poisson.mass,Fin.one_eq_mk]
    · simp [Poisson.mass,hh,Ne.symm hh]
  simp_rw [h]
  rw [prod_mul_distrib,prod_ite_eq',←Real.exp_sum,sum_neg_distrib]
  simp [mul_comm]

/-- A single prospective marked site produces no child or one child
in exactly one category. Poissonizing independently in every category
costs at most the square of its total success rate, without a factor
for the number of categories and without exposing fictitious marks. -/
theorem referenceCategorical_site_hsq (a : I→ℝ) (ha : ∀ i,0≤a i) (hA : (∑ i,a i)≤1) (W : ℕ) :
    hsq (mapLaw (referenceCategorical a ha hA) (referenceOneSite W)) (poiColors a ha W) ≤
      (∑ i,a i)^2 := by
  classical
  let P := mapLaw (referenceCategorical a ha hA) (referenceOneSite W)
  let Q := poiColors a ha W
  let s := ∑ i,a i
  let f (y : I→Option (Fin (W+2))) := √(P.mass y)*√(Q.mass y)
  have hs : 0≤s := sum_nonneg fun i _ => ha i
  have hS : 0≤1-s := sub_nonneg.mpr hA
  have hTerm : (∑ z : Option I,f (referenceOneSite W z))≤aff P Q := by
    rw [←sum_image (f := f) (fun _ _ _ _ h => referenceOneSite_injective W h)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by dsimp [f]; positivity)
  have h0 : 1-s≤f (referenceOneSite W none) := by
    have h := Real.add_one_le_exp (-s)
    change 1-s≤√(P.mass (referenceOneSite W none))*√(Q.mass (referenceOneSite W none))
    dsimp only [P,Q]
    rw [referenceOneSite_map_mass,referenceOneSite_poi_none]
    change 1-s≤√(1-s)*√(Real.exp (-s))
    calc
      _ = √(1-s)*√(1-s) := (Real.mul_self_sqrt hS).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  have h1 (i : I) : f (referenceOneSite W (some i))=a i*Real.exp (-s/2) := by
    change √(P.mass (referenceOneSite W (some i)))*√(Q.mass (referenceOneSite W (some i)))=_
    dsimp only [P,Q]
    rw [referenceOneSite_map_mass,referenceOneSite_poi_tag]
    change √(a i)*√(a i*Real.exp (-s))=_
    have hex : Real.exp (-s)=Real.exp (-s/2)*Real.exp (-s/2) := by
      rw [←Real.exp_add]
      congr 1
      ring
    rw [Real.sqrt_mul (ha i),←mul_assoc,Real.mul_self_sqrt (ha i),hex,
      Real.sqrt_mul_self (Real.exp_nonneg _)]
  rw [Fintype.sum_option] at hTerm
  simp_rw [h1,←sum_mul] at hTerm
  have hLow : 1-s+s*Real.exp (-s/2)≤aff P Q := (add_le_add_right h0 _).trans hTerm
  have he : 1-s/2≤Real.exp (-s/2) := by linarith [Real.add_one_le_exp (-s/2)]
  have hz := mul_le_mul_of_nonneg_left he hs
  change hsq P Q≤s^2
  rw [hsq_aff]
  nlinarith

end
end JSP960.CriticalQuery.Reference
