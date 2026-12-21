module

public import RegularTraceWords
public import RegularMarkLaw
public import Response.Regular.ChannelSpectrum
@[expose] public section

/-! A transfer matrix identity for the actual planted word kernel. -/
open Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

variable {k n : ℕ} (p : ℝ)
abbrev Star (k d : ℕ) := Fin d → Option (Fin k)
abbrev Port (k : ℕ) := Option (Fin k) × Option (Fin k)

def charge (n : ℕ) (u v : Port k) :=
  if v = u.swap then (headTable p n u.1 u.2)⁻¹ else 0

def starKernel (k n : ℕ) : Kernel (n+1) (Star k (n+1)) :=
  fun i j x y => charge p n (portPair x i) (portPair y j) / ((n+1:ℕ):ℝ)

theorem charge_symm (g : FixedInput (Fin k) n p) (u v : Port k) :
    charge p n u v = charge p n v u := by
  by_cases h : v = u.swap
  · subst v
    simp [charge,head_reversal g.equation g.norm u.1 u.2]
  · have h' : u ≠ v.swap := fun e => h (by rw [e,Prod.swap_swap])
    simp [charge,h,h']

private theorem transition (u v : Port k) (i j : Fin (n+1)) (h : i ≠ j) :
    Slot.step (Fin k) n p u v = ∑ w : Star k (n+1),
      starLaw p w * (if portPair w j = v then charge p n u (portPair w i) else 0) := by
  rw [Slot.entry p u v i j h,← good_sum,Slot.two,Finset.sum_div]
  refine sum_congr rfl fun w _ => ?_
  simp only [Slot.hit,Slot.singlePort,charge,div_eq_mul_inv]
  by_cases ha : portPair w.val i = u.swap <;>
    by_cases hb : portPair w.val j = v <;> simp [ha,hb]

/-- Incoming and outgoing ports at each vertex may be chosen
independently of all other vertices, provided the two slots differ. -/
theorem ring_expectation (L : ℕ) (a b : Fin (L+1) → Fin (n+1))
    (h : ∀ i, a i ≠ b i) :
    mean (starLaw p) (fun y : Fin (L+1) → Star k (n+1) =>
      ∏ i, starKernel p k n (b i) (a (i+1)) (y i) (y (i+1))) =
      Matrix.trace ((Slot.step (Fin k) n p)^(L+1)) / ((n+1:ℕ):ℝ)^(L+1) := by
  rw [trace_kernel _ L (fun w : Star k (n+1) => starLaw p w)
    (fun i w => portPair w (b i)) (fun i u w => charge p n u (portPair w (a i)))
    (fun i u v => transition p u v _ _ (h i)),Finset.sum_div]
  refine sum_congr rfl fun y _ => ?_
  dsimp only [starKernel]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,mul_div_assoc]
  congr 2
  refine Fintype.prod_equiv (Equiv.addRight (1 : Fin (L+1))) _ _ fun i => ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right]

#print axioms ring_expectation
end Marked
end Response.Regular.PairingLimit
