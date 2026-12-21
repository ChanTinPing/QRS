module

public import Response.Regular.SwitchLineBound
public import Response.Regular.SwitchedCells
public import Response.Regular.RefinedCost
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p : ℝ}

def directPrice (v : Labels C → ℝ) (I J : Finset (Option C)) :=
  selectedLine I v + selectedColumn J v + selectedCells I J v

def changedPrice (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (I J : Finset (Option C)) :=
  2*selectedLine I (rowShift p T (none,a.2)) +
    2*selectedColumn J (rowShift p T (a.1,none)) + 3*cellPrice p T a I J

theorem priced_gradients (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (hq : q p (Fintype.card C) ≠ 0) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (norm : ∑ b, letterBase p a b*T a b = 1)
    {M : ℝ} (hm : 1 ≤ M) {I J : Finset (Option C)} (hi : I ∈ starSets a.1)
    (hj : J ∈ starSets a.2) :
    let B := directPrice (rowShift p T a) I J
    bareGradient p T a I J ≤ B ∧ pinGradient p T a M I J ≤ 2*B + changedPrice p T a I J := by
  intro B
  have h : retainedSite Prod.fst Prod.snd I J (slotShift p T a) ≤ B :=
    exterior_bound I J _ (shift_total (by linarith) hq T a norm)
  refine ⟨h,?_⟩
  obtain ⟨l,r⟩ := switch_line_bound hl hq T a I J (star_set_bounds _ hi).1 (star_set_bounds _ hj).1
  have c := switched_cells hp hl small T a I J
  have n : 0 ≤ selectedCells I J (rowShift p T a) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (signed_charge I J (slotShift p T a) hm).trans ?_
  unfold changedPrice
  unfold B directPrice at h ⊢
  linarith only [h,l,r,c true true,c true false,c false true,n]

end Response.Regular
