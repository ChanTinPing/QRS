module

public import RegularStarTrace
public import Response.Regular.TwinLaw
@[expose] public section

/-! Independent changes of socket coordinates at each vertex do not
change the value of the marked cyclic integral. -/
open Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

variable {k n L : ℕ} (p : ℝ)

def linked (y : Fin (L+1) → Star k (n+1)) :=
  ∀ i, ∃ c, c ∈ Twin.menu (y i) ∧ c ∈ Twin.menu (y (i+1))

def ringProduct (k : ℕ) (a b : Fin (L+1) → Fin (n+1)) (y : Fin (L+1) → Star k (n+1)) :=
  ∏ i, starKernel p k n (b i) (a (i+1)) (y i) (y (i+1))

def linkedMean (k : ℕ) (a b : Fin (L+1) → Fin (n+1)) :=
  mean (starLaw p) (fun y => if linked y then ringProduct p k a b y else 0)

private theorem pair_perm {α : Type} [DecidableEq α] (i j k l : α) (h : i ≠ j) (e : k ≠ l) :
    ∃ σ : Equiv.Perm α, σ i = k ∧ σ j = l := by
  let σ := Equiv.swap i k
  let τ := σ.trans (Equiv.swap (σ j) l)
  have f : σ i = k := Equiv.swap_apply_left _ _
  have g : k ≠ σ j := f ▸ σ.injective.ne h
  exact ⟨τ,by rw [show τ i = Equiv.swap (σ j) l (σ i) from rfl, f,
    Equiv.swap_apply_of_ne_of_ne g e],Equiv.swap_apply_left _ _⟩

private theorem reweight (σ : Equiv.Perm (Fin (n+1))) (x : Star k (n+1)) :
    starLaw p (x ∘ σ) = starLaw p x := by
  have e : wordMass (plantedLetter (Fin k) p) (x ∘ σ) =
      wordMass (plantedLetter (Fin k) p) x :=
    Equiv.prod_comp σ (fun i => plantedLetter (Fin k) p (x i))
  rw [starLaw,starLaw,Slot.reordered,e]

private theorem menu_eq (σ : Equiv.Perm (Fin (n+1))) (x : Star k (n+1)) :
    Twin.menu (x ∘ σ) = Twin.menu x := by
  ext c
  simp only [Twin.menu,mem_filter,mem_univ,true_and,Function.comp_apply]
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact h i
  exact fun h i => h (σ i)

theorem linked_invariant (k : ℕ) (a b c d : Fin (L+1) → Fin (n+1))
    (h : ∀ i, a i ≠ b i) (e : ∀ i, c i ≠ d i) :
    linkedMean p k a b = linkedMean p k c d := by
  choose σ ha hb using fun i => pair_perm _ _ _ _ (h i) (e i)
  let r : Equiv.Perm (Fin (L+1) → Star k (n+1)) :=
    { toFun := fun y i => y i ∘ σ i
      invFun := fun y i => y i ∘ (σ i).symm
      left_inv := fun y => by funext i j; simp
      right_inv := fun y => by funext i j; simp }
  unfold linkedMean mean
  conv_lhs => rw [← Equiv.sum_comp r]
  apply sum_congr rfl
  intro y _
  have eq (i) : r y i = y i ∘ σ i := rfl
  have hl : linked (r y) ↔ linked y := by simp only [linked,eq,menu_eq]
  have hw : ringProduct p k a b (r y) = ringProduct p k c d y := by
    simp only [eq,ringProduct,starKernel,Slot.signal_perm,ha,hb]
  have mass : (∏ i, starLaw p (r y i)) = ∏ i, starLaw p (y i) := by simp only [eq,reweight]
  exact congrArg₂ (· * ·) mass (if_congr hl hw rfl)

#print axioms linked_invariant
end Marked
end Response.Regular.PairingLimit
