module

public import CriticalQueryNearTimeTriples
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

/-!
# Oriented close birth times and their readout on a genuine path
Physical old/fresh charges already specify the current parent and a
particular live neighbor. Sorting these endpoints is unnecessary: just
require the first two birth times to lie in the same backward window.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

def swapFirstTwo (u : Times) : Times := (u.2.1,u.1,u.2.2)

def orderedNearTimes (n W : ℕ) : Finset Times :=
  leftNearTimes n W ∪ (leftNearTimes n W).image swapFirstTwo

theorem orderedNearTimes_mem (n W : ℕ) (u : Times) :
    u∈orderedNearTimes n W ↔
      u.1<n ∧ u.2.1<n ∧ u.2.2<n ∧ u.1≤u.2.1+W ∧ u.2.1≤u.1+W := by
  simp only [orderedNearTimes,mem_union]
  constructor
  · rintro (h|h)
    · simp only [leftNearTimes,allBirthTimes,mem_filter,mem_product,mem_range] at h
      omega
    · obtain ⟨v,hv,he⟩ := mem_image.mp h
      subst u
      simp only [leftNearTimes,allBirthTimes,mem_filter,mem_product,mem_range] at hv
      simp only [swapFirstTwo]
      omega
  · rintro ⟨h1,h2,h3,h4,h5⟩
    by_cases hh : u.1≤u.2.1
    · left
      simp only [leftNearTimes,allBirthTimes,mem_filter,mem_product,mem_range]
      omega
    · right
      refine mem_image.mpr ⟨swapFirstTwo u,?_,rfl⟩
      simp only [swapFirstTwo,leftNearTimes,allBirthTimes,mem_filter,mem_product,mem_range]
      omega

theorem orderedNearTimes_card (n W : ℕ) :
    (orderedNearTimes n W).card≤2*n^2*(W+1) := by
  apply ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)).trans
  exact (Nat.add_le_add (leftNearTimes_card n W) (leftNearTimes_card n W)).trans_eq (by ring)

variable {X : Type*} [Fintype X]

def birthsOnPath (inc : List X→X→ℕ) : (n : ℕ)→List X→Path X n→Fin n→ℕ
  | 0,_,_,k => k.elim0
  | n+1,h,w,k => Fin.cases (inc h w.1) (birthsOnPath inc n (w.1::h) w.2) k

omit [Fintype X] in
theorem timedChooseProduct_as_prod (inc : List X→X→ℕ) (ord : ℕ→ℕ)
    (n t : ℕ) (hs : List X) (w : Path X n) :
    timedChooseProduct inc ord n t hs w =
      ∏ j : Fin n, ((birthsOnPath inc n hs w j).choose (ord (t+j.val)):ℝ) := by
  induction n generalizing t hs with
  | zero => simp [timedChooseProduct]
  | succ n ih =>
    rw [timedChooseProduct,Fin.prod_univ_succ,ih]
    simp only [birthsOnPath,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,add_zero]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [show t+1+(i:ℕ)=t+((i:ℕ)+1) by omega]

theorem true_ordered_near_time_expectation (K : List X→FiniteLaw X)
    (inc : List X→X→ℕ) (a : ℝ) (ha : 0≤a)
    (h : ∀ hs j, j≤3 → pathMean (K hs) (fun x => ((inc hs x).choose j:ℝ))≤expCoeff a j)
    (n W : ℕ) (hs : List X) :
    pathMean (pathLaw K hs n) (fun q => ∑ u∈orderedNearTimes n W,
      timedChooseProduct inc (tripleMultiplicity u.1 u.2.1 u.2.2) n 0 hs q)≤
        (2*(n:ℝ)^2*(W+1))*a^3 := by
  unfold pathMean
  simp only [mul_sum]
  rw [sum_comm]
  have hStep (u : Times) (hu : u∈orderedNearTimes n W) :
      (∑ q, (pathLaw K hs n).mass q *
        timedChooseProduct inc (tripleMultiplicity u.1 u.2.1 u.2.2) n 0 hs q)≤a^3 := by
    obtain ⟨h1,h2,h3,_,_⟩ := (orderedNearTimes_mem n W u).mp hu
    exact real_triple_time_weight K inc a ha h _ _ _ _ h1 h2 h3 hs
  have hh := sum_le_sum hStep
  rw [sum_const,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ha _))
  exact_mod_cast orderedNearTimes_card n W

#print axioms timedChooseProduct_as_prod
#print axioms true_ordered_near_time_expectation
end
end JSP960.CriticalQuery.Predictable
