module

public import TrueFourCycleHigherOffReplicaRawCap
public import TrueFourCycleHigherOffClockSwap
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def higherOffKeywisePerm {os : List Offer} {W : ℕ}
    (σ : Offer→Equiv.Perm (Fin W)) : Equiv.Perm (OfferType os×Fin W) where
  toFun z := (z.1,σ z.1.val z.2)
  invFun z := (z.1,(σ z.1.val).symm z.2)
  left_inv z := by cases z; simp
  right_inv z := by cases z; simp

theorem higher_off_keywise_raw_priority {os : List Offer} {W : ℕ}
    (σ : Offer→Equiv.Perm (Fin W)) (x : OfferType os×Fin W→ℝ) (pick : Offer→Fin W) :
    rawReplicaPriority os (x ∘ higherOffKeywisePerm σ) pick =
      rawReplicaPriority os x (fun U=>σ U (pick U)) := by
  funext U
  by_cases h : U∈os.toFinset
  · simp [rawReplicaPriority,h,higherOffKeywisePerm]
  · simp [rawReplicaPriority,h]

theorem higher_off_clock_gate_keywise_forward {os : List Offer} {W : ℕ}
    (σ : Offer→Equiv.Perm (Fin W)) (x : OfferType os×Fin W→ℝ) (k : ℕ)
    (h : higherOffTerminalClockGate k x) :
    higherOffTerminalClockGate k (x ∘ higherOffKeywisePerm σ) := by
  refine ⟨h.1.comp (higherOffKeywisePerm σ).injective,
    fun q=>h.2.1 (higherOffKeywisePerm σ q),?_⟩
  intro pick
  rw [higher_off_keywise_raw_priority]
  exact h.2.2 _

theorem higher_off_clock_gate_keywise_iff {os : List Offer} {W : ℕ}
    (σ : Offer→Equiv.Perm (Fin W)) (x : OfferType os×Fin W→ℝ) (k : ℕ) :
    higherOffTerminalClockGate k (x ∘ higherOffKeywisePerm σ) ↔
      higherOffTerminalClockGate k x := by
  constructor
  · intro h
    have hh := higher_off_clock_gate_keywise_forward (fun U=>(σ U).symm) _ k h
    have he : ((x ∘ higherOffKeywisePerm σ) ∘ higherOffKeywisePerm (fun U=>(σ U).symm)) = x := by
      funext z
      rcases z with ⟨U,i⟩
      simp [higherOffKeywisePerm]
    rwa [he] at hh
  · exact higher_off_clock_gate_keywise_forward σ x k

#print axioms higher_off_clock_gate_keywise_iff
end
end JSP960.TrueFourCycle
