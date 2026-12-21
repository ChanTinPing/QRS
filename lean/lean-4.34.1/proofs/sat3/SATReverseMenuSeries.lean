module

public import SATReverseMenuSchedule
@[expose] public section

/-! Sum over every route length under the true full-shape weights.
For a fixed extension type all levels use one and the same tax. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem billAt_series (n : ℕ) (g : ∀ k : ℕ, AddressMenu.Tax k) (u v : ℕ→ℕ→ℝ≥0∞)
    (he : ∀ k d,(∑' a,(evenMenu k d).toll (g (k+d)) a)=u k d)
    (ho : ∀ k d,(∑' a,(oddMenu k d).toll (g (k+(d+1))) a)=v k d) :
    (∑' r,billAt n r (g n)) ≤ (∑' d,u (n-d) d)+(∑' d,v (n-(d+1)) d) := by
  rw [← tsum_even_add_odd (CompleteLattice.summable (α := ℝ≥0∞)) (CompleteLattice.summable (α := ℝ≥0∞))]
  apply add_le_add
  · apply (_root_.tsum_le_tsum (α := ENNReal))
    intro d
    dsimp only
    by_cases h : d≤n
    · obtain ⟨k,rfl⟩ : ∃ k,n=k+d := ⟨n-d,(Nat.sub_add_cancel h).symm⟩
      rw [billAt_even_live,he,Nat.add_sub_cancel]
    · rw [billAt_even_empty h]
      exact bot_le
  · apply (_root_.tsum_le_tsum (α := ENNReal))
    intro d
    dsimp only
    by_cases h : d+1≤n
    · obtain ⟨k,rfl⟩ : ∃ k,n=k+(d+1) := ⟨n-(d+1),(Nat.sub_add_cancel h).symm⟩
      rw [billAt_odd_live,ho,Nat.add_sub_cancel]
    · rw [billAt_odd_empty h]
      exact bot_le

variable {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

def directlyRead (ξ : Measure A) (x : A→InteriorField) (b : Bool)
    (n : ℕ) : AddressMenu.Tax n := fun ν τ=>reverseRefreshBill ξ x ν τ (cutRead n) b

def alongside (ξ : Measure A) (x : A→InteriorField) (θ : Measure V) (z : V→ℝ) (b : Bool)
    (n : ℕ) : AddressMenu.Tax n := fun ν τ=>siblingRefreshBill ξ x θ z ν τ (cutRead n) b

theorem direct_visible_sum (n : ℕ) (ξ : Measure A) (x : A→InteriorField) :
    (∑ b : Bool,∑' r,billAt n r (directlyRead ξ x b n)) ≤
    variableReverseSeries ξ x (fun d=>n-d) (fun d=>n-(d+1)) := by
  apply Finset.sum_le_sum
  intro b _
  exact billAt_series n (directlyRead ξ x b)
    (fun k d=>actualSingleReadBill ξ x k d b) (fun k d=>actualJointReadBill ξ x k d b)
    (fun k d=>even_toll k d ξ x b) (fun k d=>odd_toll k d ξ x b)

theorem alongside_visible_sum (n : ℕ) (ξ : Measure A) (x : A→InteriorField) (θ : Measure V) (z : V→ℝ) :
    (∑ b : Bool,∑' r,billAt n r (alongside ξ x θ z b n)) ≤
    sibling_variableReverseSeries ξ x θ z (fun d=>n-d) (fun d=>n-(d+1)) := by
  apply Finset.sum_le_sum
  intro b _
  exact billAt_series n (alongside ξ x θ z b)
    (fun k d=>sibling_actualSingleReadBill ξ x θ z k d b)
    (fun k d=>sibling_actualJointReadBill ξ x θ z k d b)
    (fun k d=>sibling_even_toll k d ξ x θ z b) (fun k d=>sibling_odd_toll k d ξ x θ z b)

#print axioms direct_visible_sum
#print axioms alongside_visible_sum
end Response.SATModel.ReverseReport
