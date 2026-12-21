module

public import BookPrivateCavitySameMStaticMultiRootCrossMoments
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V J : Type*} [Fintype V] [Fintype J] [DecidableEq J]

def oriRow (r : Bool→V→Bool) (comp : V→J) (s : J→Bool) : Bool→V→Bool :=
  fun b x=>if s (comp x) then r b x else r (!b) x

noncomputable def rowSign (r : Bool→V→Bool) (x : V) : ℝ :=
  (if r false x then 1 else 0)-(if r true x then 1 else 0)

omit [Fintype V] [Fintype J] [DecidableEq J] in
theorem rowSign_oriRow (r : Bool→V→Bool) (comp : V→J) (s : J→Bool) (x : V) :
    rowSign (oriRow r comp s) x=rowSign r x*boolSign (s (comp x)) := by
  cases h : s (comp x) <;> simp [h,rowSign,oriRow,boolSign]

noncomputable def rowCrossPayoff (comp : V→J) (W : V×V→ℝ) (q : Bool→V→Bool) : ℝ :=
  ∑ xy∈crossTerms comp,W xy*rowSign q xy.1*rowSign q xy.2

omit [Fintype J] in
theorem rowCrossPayoff_after_orientation (comp : V→J) (W : V×V→ℝ) (r : Bool→V→Bool) (s : J→Bool) :
    rowCrossPayoff comp W (oriRow r comp s)=
      colorScore (crossRoster comp) (crossCoeff comp (fun xy=>W xy*rowSign r xy.1*rowSign r xy.2)) s := by
  rw [←cross_group_eq_score]
  unfold rowCrossPayoff
  simp_rw [rowSign_oriRow]
  apply Finset.sum_congr rfl
  intro xy _
  ring

theorem pairColourOrientationEquiv_value (A : V→V→Bool) (r₀ : Bool→V→Bool) (p : ℕ)
    (h₀ : colourPairAllowed A r₀ r₀ p) (comp : V→J) (rep : J→V)
    (hrep : ∀ i,comp (rep i)=i ∧ r₀ false (rep i)≠r₀ true (rep i))
    (hpath : ∀ x,r₀ false x≠r₀ true x → Relation.ReflTransGen
      (exclusiveEdge A (r₀ false) (r₀ true)) x (rep (comp x)))
    (hcomp : ∀ x y,A x y=true → r₀ false x≠r₀ true x → r₀ false y≠r₀ true y → comp x=comp y)
    (s : {s : J→Bool // colorChar (oddComponents (exclusiveRootCount comp (r₀ false) (r₀ true))
      (exclusiveRootCount comp (r₀ true) (r₀ false))) s=boolSign true }) :
    (pairColourOrientationEquiv A r₀ p h₀ comp rep hrep hpath hcomp s).1 = oriRow r₀ comp s.1 := by
  funext b x
  cases b <;> rfl

variable [DecidableEq V]

theorem actual_rowCross_payoff_null (A : V→V→Bool) (r₀ : Bool→V→Bool) (p : ℕ)
    (h₀ : colourPairAllowed A r₀ r₀ p) (comp : V→J) (rep : J→V)
    (hrep : ∀ i,comp (rep i)=i ∧ r₀ false (rep i)≠r₀ true (rep i))
    (hpath : ∀ x,r₀ false x≠r₀ true x → Relation.ReflTransGen
      (exclusiveEdge A (r₀ false) (r₀ true)) x (rep (comp x)))
    (hcomp : ∀ x y,A x y=true → r₀ false x≠r₀ true x → r₀ false y≠r₀ true y → comp x=comp y)
    (W : V×V→ℝ)
    (hO : 5≤(oddComponents (exclusiveRootCount comp (r₀ false) (r₀ true))
      (exclusiveRootCount comp (r₀ true) (r₀ false))).card) :
    pairColourE A r₀ p (rowCrossPayoff comp W)=0 ∧
      pairColourE A r₀ p (fun q=>(rowCrossPayoff comp W q)^2)=
        ∑ S∈crossRoster comp,(crossCoeff comp (fun xy=>W xy*rowSign r₀ xy.1*rowSign r₀ xy.2) S)^2 := by
  refine pairColour_cross_mean_variance A r₀ p _ hO _ _ ?_ ?_
    (pairColourOrientationEquiv A r₀ p h₀ comp rep hrep hpath hcomp) _ ?_
  · intro S hS
    exact (crossRoster_card_two comp S hS).le
  · intro hEmpty
    have h := crossRoster_card_two comp ∅ hEmpty
    simp at h
  · intro s
    rw [pairColourOrientationEquiv_value A r₀ p h₀ comp rep hrep hpath hcomp]
    exact rowCrossPayoff_after_orientation comp W r₀ s.1

end JSP960.BookPrivateCavity.SameM
