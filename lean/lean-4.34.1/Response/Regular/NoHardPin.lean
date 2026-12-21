module

public import Response.Regular.RefinedCost
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem switch_vanish (p : ℝ) (T : Labels C → Labels C → ℝ) (a x : Labels C)
    (I J : Finset (Option C)) (zero : hardCount a.1 I + hardCount a.2 J = 0)
    (hit : x.1 ∈ I ∨ x.2 ∈ J) :
    stampMass Prod.fst Prod.snd I J (slotShift p T a) x = 0 := by
  have left (hx : x.1 ∈ I) : a.1 = none := by
    by_contra h
    have g := Finset.card_pos.mpr ⟨_,hx⟩
    simp only [hardCount,h,↓reduceIte] at zero
    omega
  have right (hx : x.2 ∈ J) : a.2 = none := by
    by_contra h
    have g := Finset.card_pos.mpr ⟨_,hx⟩
    simp only [hardCount,h,↓reduceIte] at zero
    omega
  rcases hit with u | v
  · by_cases e : x.2 ∈ J <;>
      simp [stampMass,mixedDifference,pinDifference,slotShift,mask,u,e,left u]
  · by_cases e : x.1 ∈ I <;>
      simp [stampMass,mixedDifference,pinDifference,slotShift,mask,v,e,right v]

theorem no_hard_pin (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    {M : ℝ} (hm : 1 ≤ M) (I J : Finset (Option C))
    (zero : hardCount a.1 I + hardCount a.2 J = 0) :
    pinGradient p T a M I J ≤ bareGradient p T a I J := by
  refine (unmarked_charge Prod.fst Prod.snd I J (slotShift p T a) hm).trans_eq ?_
  have e (x : Labels C) : (if x.1 ∈ I ∨ x.2 ∈ J then
      |stampMass Prod.fst Prod.snd I J (slotShift p T a) x| else 0) = 0 := by
    split
    next h => rw [switch_vanish p T a x I J zero h,abs_zero]
    next => rfl
  simp only [e,Finset.sum_const_zero,zero_div,add_zero]
  rfl

theorem star_count (a : Option C) {I : Finset (Option C)} (h : I ∈ starSets a) :
    missingDegree a + hardCount a I ≤ I.card := by
  have e := (star_set_bounds a h).2
  cases a with
  | none => simpa [hardCount] using e
  | some c => simp [hardCount,missingDegree]

end Response.Regular
