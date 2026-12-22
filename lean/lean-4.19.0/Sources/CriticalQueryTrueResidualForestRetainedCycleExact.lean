module

public import CriticalQueryTrueResidualForestPhysicalCycleCount
public import CriticalQueryTrueResidualWeightedSlice
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_slice_exact_retention (H T : Finset V) (k : ℕ)
    (hT : T⊆H) (hTk : T.card≤k) (hk : k≤H.card) :
    sliceMean H k (fun S=>if T⊆S then 1 else 0)=
      ((k.descFactorial T.card:ℕ):ℝ)/(H.card.descFactorial T.card:ℝ) := by
  classical
  have hcard : (H\T).card=H.card-T.card := card_sdiff_of_subset hT
  have hR : k-T.card≤(H\T).card := by rw [hcard]; omega
  have hMeq :
      (fun S : Finset V=>if T⊆S then (1:ℝ) else 0)=
      (fun S : Finset V=>if S∩T=T then (1:ℝ) else 0) := by
    funext S
    have he : T⊆S ↔ S∩T=T := by
      rw [inter_comm]
      exact inter_eq_left.symm
    by_cases h : T⊆S
    · rw [ite_eq_left h,ite_eq_left (he.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun h'=>h (he.mpr h'))]
  rw [hMeq]
  have hB := sliceMean_batch H T T k hT (Subset.rfl) hTk hk hR (fun _=>1)
  rw [sliceMean_one _ _ hR,mul_one,card_powersetCard,card_powersetCard,hcard] at hB
  rw [hB,Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast Nat.factorial_ne_zero T.card)]
  have hN : (0:ℝ) < H.card.choose k := by exact_mod_cast Nat.choose_pos hk
  have hD : (0:ℝ) < H.card.choose T.card := by exact_mod_cast Nat.choose_pos (hTk.trans hk)
  apply (div_eq_div_iff hN.ne' hD.ne').mpr
  exact_mod_cast (Nat.mul_comm _ _).trans ((Nat.choose_mul (n:=H.card) hTk).symm.trans (Nat.mul_comm _ _))

variable [Fintype V]

theorem forest_slice_injective_cycle_exact_weight
    (A : V→V→ℝ) (n k : ℕ) [NeZero n] (hn : n≤k) (hk : k≤Fintype.card V) :
    sliceMean (univ:Finset V) k (fun S=>∑ g : (Fin n→V),
      if Function.Injective g ∧ (univ.image g)⊆S then forestCyclicTapeWeight A g else 0)=
        (((k.descFactorial n:ℕ):ℝ)/((Fintype.card V).descFactorial n:ℝ))*
        forestInjectiveCycleWeight (n:=n) A := by
  classical
  unfold forestInjectiveCycleWeight
  rw [sliceMean_sum,mul_sum]
  apply sum_congr rfl
  intro g _
  by_cases hg : Function.Injective g
  · rw [ite_eq_left hg]
    have hc : (univ.image g).card=n := by
      rw [card_image_of_injective univ hg,card_univ,Fintype.card_fin]
    have he :
        (fun S : Finset V=>if Function.Injective g ∧ univ.image g⊆S then
          forestCyclicTapeWeight A g else 0)=
          (fun S : Finset V=>forestCyclicTapeWeight A g*(if univ.image g⊆S then 1 else 0)) := by
      funext S
      by_cases hS : univ.image g⊆S
      · rw [ite_eq_left ⟨hg,hS⟩,ite_eq_left hS,mul_one]
      · rw [ite_eq_right (fun h=>hS h.2),ite_eq_right hS,mul_zero]
    rw [he,sliceMean_smul,forest_slice_exact_retention _ _ k (subset_univ _)
      (by simpa only [hc] using hn) (by simpa only [card_univ] using hk),hc,card_univ]
    ring
  · rw [ite_eq_right hg,mul_zero]
    have he :
        (fun S : Finset V=>if Function.Injective g ∧ univ.image g⊆S then
          forestCyclicTapeWeight A g else 0)=(fun _=>0) := by
      funext S
      exact ite_eq_right (fun h=>hg h.1)
    rw [he]
    unfold sliceMean
    simp only [sum_const_zero,zero_div]

end
end JSP960.CriticalQuery.FixedSample

