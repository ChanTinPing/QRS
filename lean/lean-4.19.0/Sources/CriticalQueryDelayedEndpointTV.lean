module

public import CriticalQueryExactMarkTV
@[expose] public section

/-! Average-cost comparison of exact categorical histories. The proof
never divides by the probability of a rare recent mark record. -/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {A : Type*} [Fintype A]

def averagePathBudget (K : List A→FiniteLaw A) (cost : List A→ℝ) (h : List A) : ℕ→ℝ
  | 0 => 0
  | n+1 => cost h+pathMean (K h) (fun a=>averagePathBudget K cost (a::h) n)

theorem halfMassL1_path_average (K L : List A→FiniteLaw A) (cost : List A→ℝ)
    (hLocal : ∀ h,halfMassL1 (K h) (L h)≤cost h) (n : ℕ) (h : List A) :
    halfMassL1 (pathLaw K h n) (pathLaw L h n)≤averagePathBudget K cost h n := by
  induction n generalizing h with
  | zero => simp [halfMassL1,pathLaw,averagePathBudget]
  | succ n ih =>
    change halfMassL1 (join (K h) (fun a=>pathLaw K (a::h) n))
      (join (L h) (fun a=>pathLaw L (a::h) n))≤cost h+pathMean (K h) (fun a=>averagePathBudget K cost (a::h) n)
    apply (halfMassL1_join _ _ _ _).trans
    apply add_le_add (hLocal h)
    unfold pathMean
    exact sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (ih (a::h)) ((K h).nonneg a)

theorem eventTV_path_average (K L : List A→FiniteLaw A) (cost : List A→ℝ)
    (hLocal : ∀ h,halfMassL1 (K h) (L h)≤cost h) (n : ℕ) (h : List A) :
    EventTVBound (pathLaw K h n).mass (pathLaw L h n).mass (averagePathBudget K cost h n) :=
  fun set=>(eventTV_of_halfMassL1 (pathLaw K h n) (pathLaw L h n) set).trans
    (halfMassL1_path_average K L cost hLocal n h)

theorem delayed_categorical_expected_cost {Z H : Type*} [Fintype Z] [Fintype H] [DecidableEq Z]
    (P : FiniteLaw H) (Q : H→FiniteLaw Z) (z0 : Z) (a : H→Z→A→ℝ) (target : A→ℝ)
    (β η : ℝ) (ha : ∀ h z i,0≤a h z i) (hβ : ∀ h z,(∑ i,a h z i)≤β)
    (hβ1 : β≤1) (ht : ∀ i,0≤target i) (hT : (∑ i,target i)≤1)
    (hBias : ∀ h,hazardL1 (hazardMean (Q h) (a h)) target≤η) :
    (∑ h,P.mass h*(∑ z,(Q h).mass z*
      halfMassL1 (categoricalHazard (a h z) (ha h z) ((hβ h z).trans hβ1))
        (categoricalHazard target ht hT)))≤
      η+4*β*(∑ h,P.mass h*(∑ z∈univ.erase z0,(Q h).mass z)) := by
  have hLocal h z : halfMassL1 (categoricalHazard (a h z) (ha h z) ((hβ h z).trans hβ1))
      (categoricalHazard target ht hT)≤hazardL1 (a h z) (hazardMean (Q h) (a h))+η :=
    ((categorical_halfMassL1_le _ _ _ _ _ _).trans (hazardL1_triangle _ _ _)).trans
      (add_le_add_right (hBias h) _)
  have h := sum_le_sum (s:=(univ : Finset H)) (fun h _=>mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=(univ : Finset Z)) (fun z _=>mul_le_mul_of_nonneg_left (hLocal h z) ((Q h).nonneg z)))
    (P.nonneg h))
  simp only [mul_add,sum_add_distrib,←sum_mul,FiniteLaw.total,one_mul] at h
  have hDel := delay_mark_cells_l1 P Q z0 a β ha hβ
  exact h.trans ((add_le_add_left hDel _).trans_eq (add_comm _ _))

#print axioms eventTV_path_average
#print axioms delayed_categorical_expected_cost
end
end JSP960.CriticalQuery.Predictable
