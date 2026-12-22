module

public import CriticalQueryPhysicalOrderedAtom
@[expose] public section

/-! Conditional on its image, an ordered query is a uniform permutation
of that image. This is the bridge from 'sample once, reveal sets, then
independently shuffle children' to sequential physical ordered sampling. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordered_draw_chosen_set_atom (B S : Finset V) (m : ℕ) (hB : m≤B.card)
    (hS : S∈B.powersetCard m) (w : Path (Option V) m)
    (hSW : drawnOrderFinset m w=S) :
    (trueUniformOrderedDraw m B hB).mass w=
      (retainedSliceLaw B m hB).mass S *
        (trueUniformOrderedDraw m S (mem_powersetCard.mp hS).2.ge).mass w := by
  classical
  have hGeom : orderedDrawAdmissible B m w ↔ orderedDrawAdmissible S m w := by
    rw [ordered_draw_admissible_iff_geometry B,ordered_draw_admissible_iff_geometry S,hSW]
    have hSub := (mem_powersetCard.mp hS).1
    simp [hSub]
  rw [ordered_draw_atom B,ordered_draw_atom S]
  by_cases hw : orderedDrawAdmissible B m w
  · have hws := hGeom.mp hw
    rw [ite_eq_left hw,ite_eq_left hws]
    change 1/(B.card.descFactorial m:ℝ)=
      (if S∈B.powersetCard m then 1/((B.powersetCard m).card:ℝ) else 0)*
      (1/(S.card.descFactorial m:ℝ))
    rw [ite_eq_left hS,card_powersetCard,(mem_powersetCard.mp hS).2,Nat.descFactorial_self,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    ring
  · rw [ite_eq_right hw,ite_eq_right (mt hGeom.mpr hw),mul_zero]

theorem ordered_draw_invalid_image_zero (B : Finset V) (m : ℕ) (hB : m≤B.card)
    (w : Path (Option V) m) (h : ¬drawnOrderFinset m w∈B.powersetCard m) :
    (trueUniformOrderedDraw m B hB).mass w=0 := by
  classical
  rw [ordered_draw_atom,ite_eq_right]
  intro hw
  apply h
  obtain ⟨hN,hL,hS⟩:=ordered_draw_admissible_geometry B m w hw
  have hCard : (drawnOrderFinset m w).card=m := by
    rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hL]
  exact mem_powersetCard.mpr ⟨hS,hCard⟩

theorem ordered_draw_sampling_then_shuffling_mass (B : Finset V) (m : ℕ)
    (hB : m≤B.card) (w : Path (Option V) m) :
    (trueUniformOrderedDraw m B hB).mass w =
      ∑ S : Finset V,if hS : S∈B.powersetCard m then
        (retainedSliceLaw B m hB).mass S *
          (trueUniformOrderedDraw m S (mem_powersetCard.mp hS).2.ge).mass w
        else 0 := by
  classical
  rw [sum_eq_single (drawnOrderFinset m w)]
  · split
    next h =>
      exact ordered_draw_chosen_set_atom B _ m hB h w rfl
    next h =>
      exact ordered_draw_invalid_image_zero B m hB w h
  · intro S _ hDiff
    split
    next hS =>
      have h0 : (trueUniformOrderedDraw m S (mem_powersetCard.mp hS).2.ge).mass w=0 := by
        rw [ordered_draw_atom,ite_eq_right]
        intro h
        obtain ⟨hN,hL,hF⟩:=ordered_draw_admissible_geometry S m w h
        have hc : (drawnOrderFinset m w).card=S.card := by
          rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hL,(mem_powersetCard.mp hS).2]
        exact hDiff (eq_of_subset_of_card_le hF hc.ge).symm
      rw [h0,mul_zero]
    next => rfl
  · simp

#print axioms ordered_draw_sampling_then_shuffling_mass
end
end JSP960.CriticalQuery.FixedSample

