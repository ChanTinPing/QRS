module

public import BookJointSurvivalLedger
public import BookJointSurvivalNormalizedMax
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

def EdgeMassScaledSmall {X : ℕ→Type*} (L : (n : ℕ)→OutcomeLaw (X n))
    (s : ℕ→ℝ) (f : (n : ℕ)→X n→ℝ) : Prop :=
  ∀ ε>0,Tendsto (fun n=>prob (L n) (fun x=>decide (ε*s n< |f n x|))) atTop (𝓝 0)

theorem edge_mass_scaled_small_transfer {X : ℕ→Type*} (L : (n : ℕ)→OutcomeLaw (X n))
    (s : ℕ→ℝ) (f g : (n : ℕ)→X n→ℝ)
    (hGap : EdgeMassScaledSmall L s (fun n x=>f n x-g n x)) :
    EdgeMassScaledSmall L s f ↔ EdgeMassScaledSmall L s g := by
  have hOne (f g : (n : ℕ)→X n→ℝ)
      (hB : EdgeMassScaledSmall L s (fun n x=>f n x-g n x))
      (hG : EdgeMassScaledSmall L s g) : EdgeMassScaledSmall L s f := by
    intro ε hε
    let c := ε/2
    have hc : 0<c := half_pos hε
    have hSum := (hB c hc).add (hG c hc)
    rw [add_zero] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum (Eventually.of_forall ?_) (Eventually.of_forall ?_)
    · intro n
      exact sum_nonneg fun z hz=>mul_nonneg ((L n).weight_nonneg z hz)
        (by unfold bit; split <;> norm_num)
    · intro n
      let P (x : X n) := decide (c*s n< |f n x-g n x|)
      let Q (x : X n) := decide (c*s n< |g n x|)
      refine (prob_mono_on (L n) _ (fun w=>P w || Q w) (fun x _ hX=>?_)).trans (finite_prob_or_bound (L n) P Q)
      rw [Bool.or_eq_true]
      by_contra hNo
      have ⟨hA,hC⟩ := not_or.mp hNo
      have ha : |f n x-g n x|≤c*s n := by
        apply le_of_not_gt
        exact fun h=>hA (decide_eq_true h)
      have hg : |g n x|≤c*s n := by
        apply le_of_not_gt
        exact fun h=>hC (decide_eq_true h)
      have hv := of_decide_eq_true hX
      have hT := abs_add_le (f n x-g n x) (g n x)
      rw [sub_add_cancel] at hT
      dsimp [c] at ha hg
      linarith only [hT,ha,hg,hv]
  have hRev : EdgeMassScaledSmall L s (fun n x=>g n x-f n x) := by
    intro ε hε
    simpa only [abs_sub_comm] using hGap ε hε
  exact ⟨hOne g f hRev,hOne f g hGap⟩

#print axioms edge_mass_scaled_small_transfer

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
