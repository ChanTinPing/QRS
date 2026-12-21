module

public import TrueFourCycleRestoreTwoGateAlgebra
public import TrueFourCycleRestoreTwoMarkMax
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

noncomputable def restoreRealBit (P : Prop) : ℝ := if P then 1 else 0

def restorePrivateLeft (life : Fin 4→ℝ) (chord t : ℝ) : Prop :=
  t < life 0 ∧ t < life 1 ∧ t < chord

def restorePrivateRight (life : Fin 4→ℝ) (chord s : ℝ) : Prop :=
  s < life 2 ∧ s < life 3 ∧ s < chord

theorem restore_private_interaction_at_marks (life : Fin 4→ℝ) (chord t s : ℝ)
    (ht : t≤1) (hs : s≤1) (before : Bool) :
    restoreRimInteraction 0 (restoreRealBit (1<life 0)) (restoreRealBit (1<life 1))
      (restoreRealBit (1<life 2)) (restoreRealBit (1<life 3))
      (decide (restorePrivateLeft life chord t)) (decide (restorePrivateRight life chord s)) before =
    restoreRealBit ((∀ i,1 < life i) ∧ max t s < chord) := by
  rw [restore_rim_interaction_zero]
  by_cases hL : ∀ i,1 < life i
  · have h₀ : t<life 0 := ht.trans_lt (hL 0)
    have h₁ : t<life 1 := ht.trans_lt (hL 1)
    have h₂ : s<life 2 := hs.trans_lt (hL 2)
    have h₃ : s<life 3 := hs.trans_lt (hL 3)
    simp [restorePrivateLeft,restorePrivateRight,h₀,h₁,h₂,h₃,true_and,
      restoreRealBit,if_pos (hL 0),if_pos (hL 1),if_pos (hL 2),if_pos (hL 3),
      one_mul,hL,max_lt_iff,Bool.and_eq_true,decide_eq_true_eq]
  · have hn : ¬(1<life 0 ∧ 1<life 1 ∧ 1<life 2 ∧ 1<life 3) := by
      rintro ⟨h₀,h₁,h₂,h₃⟩
      exact hL (fun i=>by fin_cases i; exacts [h₀,h₁,h₂,h₃])
    by_cases h₀ : 1<life 0 <;> by_cases h₁ : 1<life 1 <;> by_cases h₂ : 1<life 2 <;> by_cases h₃ : 1<life 3 <;>
      simp [restoreRealBit,hL,h₀,h₁,h₂,h₃] at hn ⊢

theorem restore_five_lifetime_shared_chord_at_marks
    (ν : Fin 4→Measure ℝ) (ρ : Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    [IsProbabilityMeasure ρ] (t s : ℝ) :
    (((Measure.pi ν).prod ρ) {z : (Fin 4→ℝ)×ℝ |
      (∀ i,1 < z.1 i) ∧ max t s < z.2}).toReal =
      (∏ i,(ν i (Ioi 1)).toReal)*(ρ (Ioi (max t s))).toReal := by
  have he : {z : (Fin 4→ℝ)×ℝ | (∀ i,1<z.1 i) ∧ max t s<z.2}=
      (Set.univ.pi (fun _ : Fin 4=>Ioi (1:ℝ))) ×ˢ Ioi (max t s) := by
    ext z
    simp [Set.mem_pi]
  rw [he,Measure.prod_prod,Measure.pi_pi,ENNReal.toReal_mul,ENNReal.toReal_prod]

end
end JSP960.TrueFourCycle
