module

public import BookPrivateCavitySameMStaticObservedCommon
public import BookPrivateCavitySameMFibers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {G S : Type*} [Fintype G] [DecidableEq S]

noncomputable def uniformMatchingSection (size : G→S) (P : G→ℝ) (j : S) : ℝ :=
  (∑ g∈Finset.univ.filter (fun g=>size g=j),P g)/
    ((Finset.univ.filter (fun g=>size g=j)).card:ℝ)

theorem uniformMatchingSection_nonneg (size : G→S) (P : G→ℝ) (hP : ∀ g,0≤P g) (j : S) :
    0≤uniformMatchingSection size P j :=
  div_nonneg (Finset.sum_nonneg (fun g _=>hP g)) (Nat.cast_nonneg _)

theorem uniformMatchingSection_section_mass (size : G→S) (P : G→ℝ) (j : S) :
    (∑ g∈Finset.univ.filter (fun g=>size g=j),uniformMatchingSection size P (size g)) =
      ∑ g∈Finset.univ.filter (fun g=>size g=j),P g := by
  classical
  let U := Finset.univ.filter (fun g=>size g=j)
  have he (g : G) (hg : g∈U) : size g=j := (Finset.mem_filter.mp hg).2
  change (∑ g∈U,uniformMatchingSection size P (size g))=∑ g∈U,P g
  calc
    _ = ∑ _g∈U,uniformMatchingSection size P j :=
      Finset.sum_congr rfl (fun g hg=>by rw [he g hg])
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,uniformMatchingSection]
      change (U.card:ℝ)*((∑ g∈U,P g)/(U.card:ℝ))=_
      by_cases h : U.Nonempty
      · have hc : (U.card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr h
        rw [mul_comm,div_mul_cancel₀ _ hc]
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem uniformMatchingSection_total [Fintype S] (size : G→S) (P : G→ℝ) :
    (∑ g,uniformMatchingSection size P (size g))=∑ g,P g := by
  rw [←Finset.sum_fiberwise (g:=size) (f:=fun g=>uniformMatchingSection size P (size g))]
  simp_rw [uniformMatchingSection_section_mass]
  exact Finset.sum_fiberwise _ _ _


theorem uniformMatchingSection_independent_mask {K Y : Type*} [Fintype K] [Fintype Y]
    [DecidableEq Y] [Fintype S] (size : G→S) (P : G→ℝ)
    (mask : K→ℝ) (hP : ∀ g,0≤P g) (hMass : ∑ g,P g≤1)
    (hm : ∀ k,0≤mask k) (hmass : ∑ k,mask k=1)
    (observe : G×K→Y) (mObs : Y→S) (maskObs : Y→K)
    (hmObs : ∀ g k,mObs (observe (g,k))=size g)
    (hkObs : ∀ g k,maskObs (observe (g,k))=k)
    (kept : G×K→Bool) (visible : Y→Bool) (moment : G×K→ℝ) (B : ℝ)
    (hMom : ∀ x,0≤moment x) (hB : 0≤B)
    (hLocal : ∀ y, visible y=true →
      (∑ x ∈ Finset.univ.filter (fun x=>observe x=y), moment x)≤
        B*((Finset.univ.filter (fun x=>observe x=y)).card:ℝ))
    (hKeep : ∀ x, kept x=true → visible (observe x)=true) :
    (∑ g, min (P g) (uniformMatchingSection size P (size g)) *
      (∑ k, mask k*(if kept (g,k) then moment (g,k) else 0)))≤B := by
  classical
  let Q := uniformMatchingSection size P
  let W (y : Y) := Q (mObs y)*mask (maskObs y)
  have hW (g : G) (k : K) : W (observe (g,k))=Q (size g)*mask k := by
    simp [W,hmObs,hkObs]
  have hTotal : (∑ x : G×K,W (observe x))≤1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hW,←Finset.mul_sum,hmass,mul_one]
    exact (uniformMatchingSection_total size P).trans_le hMass
  have h := common_observation_weighted_moment observe
    (fun x=>P x.1*mask x.2) W kept visible moment B
    (fun y=>mul_nonneg (uniformMatchingSection_nonneg size P hP _) (hm _))
    hMom hB hTotal hLocal hKeep
  convert h using 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hW]
  have hmin (a b c : ℝ) (hc : 0≤c) : min (a*c) (b*c)=min a b*c := by
    rcases le_total a b with hab|hba
    · rw [min_eq_left hab,min_eq_left (mul_le_mul_of_nonneg_right hab hc)]
    · rw [min_eq_right hba,min_eq_right (mul_le_mul_of_nonneg_right hba hc)]
  rw [hmin _ _ _ (hm k)]
  ring

end JSP960.BookPrivateCavity.SameM
