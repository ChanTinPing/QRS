module

public import Response.Regular.SelectionSum
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

def starSets (a : Option C) :=
  match a with
  | none => pairSubsets (hardSet C)
  | some _ => (alternatives a).powerset

def starView (d : ℕ) (a : Option C) : PinView (starRule (Fin d) a) := by
  cases a with
  | none => exact softView (hardSet C)
  | some i => exact hardView (alternatives (some i)) (alternatives (some i))

theorem covers_star (n : ℕ) (a : Option C) : CoversCodes (starView n a) (starSets a) := by
  cases a with
  | none => exact covers_soft _
  | some i => exact covers_hard _

theorem star_set_bounds (a : Option C) {I : Finset (Option C)} (h : I ∈ starSets a) :
    I ⊆ alternatives a ∧ missingDegree a ≤ I.card := by
  cases a with
  | none =>
    obtain ⟨s,t⟩ := Finset.mem_filter.mp h
    have m : alternatives (none : Option C) = hardSet C :=
      Finset.erase_eq_of_notMem (by simp [hardSet])
    exact ⟨m.symm ▸ Finset.mem_powerset.mp s,t⟩
  | some i => exact ⟨Finset.mem_powerset.mp h,Nat.zero_le _⟩

def starInput (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z : ℝ) (b : Labels C) (s t : Bool) :=
  letterBase p a b + z*slotShift p T a b s t

def pinAvoid (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z : ℝ) (I J : Finset (Option C)) :=
  retainedSite Prod.fst Prod.snd I J (starInput p T a z)

def pinActive (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z : ℝ) (I J : Finset (Option C)) :=
  activeSite Prod.fst Prod.snd I J (starInput p T a z)

def pinGradient (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (M : ℝ) (I J : Finset (Option C)) :=
  chargedSite Prod.fst Prod.snd I J (slotShift p T a) M

def setCost (p : ℝ) (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z M : ℝ) (I J : Finset (Option C)) :=
  let r := I.card + J.card
  (2:ℝ)^r * (M^r * exp (2+(r:ℝ)-((d+1:ℕ):ℝ)*(1-pinAvoid p T a z I J)) *
    (((d+1:ℕ):ℝ)*pinGradient p T a M I J)^2)

theorem star_set_cost (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z : ℝ) {M : ℝ} (hm : 1 ≤ M)
    (cap : ∀ I ∈ starSets a.1, ∀ J ∈ starSets a.2,
      ((d+1:ℕ):ℝ)*pinActive p T a z I J ≤ ((I.card+J.card:ℕ):ℝ)*M) :
    pinCost p d T a z ≤ ∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2, setCost p d T a z M I J := by
  let R := starRule (Fin (d+1)) a.1
  let S := starRule (Fin (d+1)) a.2
  let f := fun (_ : Fin (d+1)) b (_ _ : Bool) => letterBase p a b
  let g := fun (_ : Fin (d+1)) => slotShift p T a
  let m := fun u v => twiceMarked Finset.univ (siteSum R S Prod.fst Prod.snd f u v)
    (siteSum R S Prod.fst Prod.snd g u v) z
  refine (selection_sum (covers_star (d+1) a.1) (covers_star (d+1) a.2) m).trans ?_
  refine Finset.sum_le_sum fun I i => Finset.sum_le_sum fun J j => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (2:ℝ)^(I.card+J.card))
  have e := charged_block (starView (d+1) a.1) (starView (d+1) a.2) I J
    Prod.fst Prod.snd f g hm z
  simp only [f,g,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  exact e (cap I i J j)

end Response.Regular
