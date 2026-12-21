module

public import SATReversePhysicalMenus
public import SATReverseActualSiblingSeries
@[expose] public section

/-! Exact reindexing of a menu across original bare cells. There is
no multiplicity factor proportional to depth, population, or number of
possible ancestral histories. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory 
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport
namespace AddressMenu
variable {n : ℕ} {I : Type} (M : AddressMenu n I)
abbrev Tax (n : ℕ) := Measure (FieldWindow n)→Measure (FieldWindow n)→ℝ≥0∞

def toll (g : Tax n) (a : BareShape n) :=
  ∑' i,if a=M.shape i then
    actualShapeMass n a * g (finiteBareCell n a) (M.cell i).law else 0

theorem toll_sum (g : Tax n) :
    (∑' a,M.toll g a) =
    ∑' i,actualShapeMass n (M.shape i) * g (finiteBareCell n (M.shape i)) (M.cell i).law := by
  unfold toll
  rw [(_root_.tsum_comm (α := ENNReal))]
  apply tsum_congr
  intro i
  rw [tsum_eq_single (M.shape i)]
  · simp
  · intro a ha
    exact ite_eq_right ha

theorem toll_bound {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (W : ActualWordSides J) (E : ExitCode J RouteDigit) (r : List Bool) (b : J)
    (a : BareShape n) (g : Tax n) (hz : ∀ ν,g ν ν=0) :
    actualRouteRead W r b (fun _ p=>actualShapeMass n a *
      g (finiteBareCell n a) (M.read a (E.path p)).law) ≤ M.toll g a := by
  exact M.address_bound W E r b a (fun τ=>actualShapeMass n a * g (finiteBareCell n a) τ)
    (by rw [hz,mul_zero])

end AddressMenu

variable {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

theorem even_toll (k d : ℕ) (ξ : Measure A) (x : A→InteriorField) (b : Bool) :
    (∑' a,(evenMenu k d).toll (fun ν τ=>reverseRefreshBill ξ x ν τ (cutRead (k+d)) b) a) =
    actualSingleReadBill ξ x k d b := by
  rw [AddressMenu.toll_sum,(_root_.tsum_sigma' (α := ENNReal))]
  apply tsum_congr
  intro s
  rw [(_root_.tsum_sigma' (α := ENNReal)),tsum_fintype]
  rfl

theorem odd_toll (k d : ℕ) (ξ : Measure A) (x : A→InteriorField) (b : Bool) :
    (∑' a,(oddMenu k d).toll (fun ν τ=>reverseRefreshBill ξ x ν τ (cutRead (k+(d+1))) b) a) =
    actualJointReadBill ξ x k d b := by
  rw [AddressMenu.toll_sum,(_root_.tsum_sigma' (α := ENNReal))]
  apply tsum_congr
  intro s
  rw [(_root_.tsum_sigma' (α := ENNReal)),tsum_fintype]
  rfl

theorem sibling_even_toll (k d : ℕ) (ξ : Measure A) (x : A→InteriorField) (θ : Measure V)
    (z : V→ℝ) (b : Bool) :
    (∑' a,(evenMenu k d).toll (fun ν τ=>siblingRefreshBill ξ x θ z ν τ (cutRead (k+d)) b) a) =
    sibling_actualSingleReadBill ξ x θ z k d b := by
  rw [AddressMenu.toll_sum,(_root_.tsum_sigma' (α := ENNReal))]
  apply tsum_congr
  intro s
  rw [(_root_.tsum_sigma' (α := ENNReal)),tsum_fintype]
  rfl

theorem sibling_odd_toll (k d : ℕ) (ξ : Measure A) (x : A→InteriorField) (θ : Measure V)
    (z : V→ℝ) (b : Bool) :
    (∑' a,(oddMenu k d).toll (fun ν τ=>siblingRefreshBill ξ x θ z ν τ (cutRead (k+(d+1))) b) a) =
    sibling_actualJointReadBill ξ x θ z k d b := by
  rw [AddressMenu.toll_sum,(_root_.tsum_sigma' (α := ENNReal))]
  apply tsum_congr
  intro s
  rw [(_root_.tsum_sigma' (α := ENNReal)),tsum_fintype]
  rfl

#print axioms even_toll
#print axioms odd_toll
#print axioms sibling_even_toll
#print axioms sibling_odd_toll
end Response.SATModel.ReverseReport
