module

public import Response.Regular.StarTestFactor
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

def pinScale (p : ℝ) (d : ℕ) (a : Labels C) :=
  pairScale p (d+1) a / fiber (centres (d:=d)) (pairedLaw p) a

theorem star_pin_moment (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (z : ℝ) (a : Labels C) :
    starPath (centres (d:=d)) wordPorts (pairedLaw p) T a z =
      pinScale p d a * pinMoment (starRule (Fin (d+1)) a.1) (starRule (Fin (d+1)) a.2)
        Prod.fst Prod.snd (fun _ b s t => letterBase p a b + z*slotShift p T a b s t) := by
  unfold starPath pinScale
  rw [div_mul_eq_mul_div]
  congr 1
  refine Eq.trans ?_ ((good_product_sum p (starTest T z a (d:=d))).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [centres,wordPorts,starTest,mul_ite,mul_zero]
    rfl
  · rw [← Equiv.sum_comp (unzipLetters C (d+1)),pinMoment,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => star_test_factor hp hq T z a x

theorem star_pin_remainder (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (a : Labels C) :
    let R := starRule (Fin (d+1)) a.1
    let S := starRule (Fin (d+1)) a.2
    let A := siteSum R S Prod.fst Prod.snd (fun _ b _ _ => letterBase p a b)
    let B := siteSum R S Prod.fst Prod.snd (fun _ b => slotShift p T a b)
    let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T a
    ∃ z ∈ Set.Ioo (0:ℝ) 1, 2*(F 1 - F 0 - deriv F 0) =
      pinScale p d a * ∑ u ∈ R.states, ∑ v ∈ S.states, R.coeff u * S.coeff v *
        twiceMarked Finset.univ (A u v) (B u v) z := by
  intro R S A B F
  exact pin_remainder R S Prod.fst Prod.snd (fun _ b _ _ => letterBase p a b)
    (fun _ b => slotShift p T a b) (pinScale p d a) F (fun z => star_pin_moment hp hq T z a)

end Response.Regular
