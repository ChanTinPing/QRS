module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Positive chronological word mass, without a path injectivity condition. -/
def effectiveWalkMass : List (Matrix V V ℝ)→V→ℝ
  | [],_ => 1
  | M::Ms,u => ∑ v,M u v*effectiveWalkMass Ms v

/-- Mass paying one prescribed old-label hit. Seen records all visited
labels (including protected labels), not just the currently active word. -/
def effectiveWalkRepeatAt : List (Matrix V V ℝ)→ℕ→V→List V→ℝ
  | [],_,_,_ => 0
  | M::Ms,0,u,seen => ∑ v ∈ seen.toFinset,M u v*effectiveWalkMass Ms v
  | M::Ms,j+1,u,seen => ∑ v,M u v*effectiveWalkRepeatAt Ms j v (v::seen)

omit [DecidableEq V] in
theorem effective_walk_mass_bound (Ms : List (Matrix V V ℝ)) {p : ℝ} (hp : 0≤p)
    (h0 : ∀ M∈Ms,∀ u v,0≤M u v) (hrow : ∀ M∈Ms,∀ u, (∑ v,M u v)≤p) (u : V) :
    0≤effectiveWalkMass Ms u ∧ effectiveWalkMass Ms u≤p^Ms.length := by
  induction Ms generalizing u with
  | nil => norm_num [effectiveWalkMass]
  | cons M Ms ih =>
    have hm := h0 M (by simp)
    have hi v := ih (fun A hA=>h0 A (by simp [hA])) (fun A hA=>hrow A (by simp [hA])) v
    constructor
    · exact sum_nonneg fun v _=>mul_nonneg (hm u v) (hi v).1
    · calc
        _ ≤ ∑ v,M u v*p^Ms.length := sum_le_sum fun v _=>mul_le_mul_of_nonneg_left (hi v).2 (hm u v)
        _ = (∑ v,M u v)*p^Ms.length := (sum_mul _ _ _).symm
        _ ≤ p*p^Ms.length := mul_le_mul_of_nonneg_right (hrow M (by simp) u) (pow_nonneg hp _)
        _ = p^(M::Ms).length := by simp [pow_succ,mul_comm]

/-- Pay q for one bad birth in an m-step chronological word. The number
of eligible previous labels is at most the original list length plus the
number of previously read positions. All other steps pay their row cap. -/
theorem effective_walk_repeat_at_bound (Ms : List (Matrix V V ℝ)) {p q : ℝ}
    (hp : 0≤p) (hq : 0≤q)
    (h0 : ∀ M∈Ms,∀ u v,0≤M u v)
    (hentry : ∀ M∈Ms,∀ u v,M u v≤q) (hrow : ∀ M∈Ms,∀ u,(∑ v,M u v)≤p)
    (j : ℕ) (hj : j<Ms.length) (u : V) (seen : List V) :
    effectiveWalkRepeatAt Ms j u seen≤((seen.length+j:ℕ):ℝ)*q*p^(Ms.length-1) := by
  induction Ms generalizing j u seen with
  | nil => simp at hj
  | cons M Ms ih =>
    have hm := h0 M (by simp)
    have hqM := hentry M (by simp)
    have hrM := hrow M (by simp)
    have hrest (v : V) := effective_walk_mass_bound Ms hp
      (fun A ha=>h0 A (by simp [ha])) (fun A ha=>hrow A (by simp [ha])) v
    cases j with
    | zero =>
      have hCard : (seen.toFinset.card:ℝ)≤seen.length := by exact_mod_cast seen.toFinset_card_le
      calc
        _ ≤ ∑ v ∈ seen.toFinset,q*p^Ms.length := by
          apply sum_le_sum
          intro v _
          exact mul_le_mul (hqM u v) (hrest v).2 (hrest v).1 hq
        _ = (seen.toFinset.card:ℝ)*(q*p^Ms.length) := by simp
        _ ≤ (seen.length:ℝ)*(q*p^Ms.length) :=
          mul_le_mul_of_nonneg_right hCard (mul_nonneg hq (pow_nonneg hp _))
        _ = _ := by simp [mul_assoc]
    | succ j =>
      have hj' : j<Ms.length := by simpa using hj
      let b := ((seen.length + (j+1):ℕ):ℝ)*q*p^(Ms.length-1)
      have hb : 0≤b := by dsimp [b]; positivity
      have hLater (v : V) : effectiveWalkRepeatAt Ms j v (v::seen)≤b := by
        have H := ih (fun A ha=>h0 A (by simp [ha])) (fun A ha=>hentry A (by simp [ha]))
          (fun A ha=>hrow A (by simp [ha])) j hj' v (v::seen)
        simpa [b,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H
      calc
        _ ≤ ∑ v,M u v*b := sum_le_sum fun v _=>mul_le_mul_of_nonneg_left (hLater v) (hm u v)
        _ = (∑ v,M u v)*b := (sum_mul _ _ _).symm
        _ ≤ p*b := mul_le_mul_of_nonneg_right (hrM u) hb
        _ = _ := by
          dsimp [b]
          have hLen : Ms.length=Ms.length-1+1 := by omega
          conv_rhs => rw [hLen,pow_succ]
          ring

#print axioms effective_walk_repeat_at_bound
end
end JSP960.TrueFourCycle
