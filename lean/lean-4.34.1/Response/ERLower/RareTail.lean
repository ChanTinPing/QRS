module

public import Response.ERLower.RareWitness
public import Response.SATGraph.IidTail
@[expose] public section

/-! A small probability from an iid test becomes proportional to the
actual local defect expectation, without conditioning the iid law on
the presence or location of a witness. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

theorem rare_witness_lower_tail (μ : Probe.Law X) (f : (I → X) → ℝ) (g : X → ℝ)
    (hg : ∀ x,0 ≤ g x) {T R B δ : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hR : 0 ≤ R)
    (hI : 0 < Fintype.card I)
    (hf : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x-f y| ≤ B)
    (hmean : T+B+R ≤ avg (iid μ I) f)
    (hw : ∀ a, f a < T → ∃ i, δ ≤ g (a i)) :
    probOf (iid μ I) (fun a => f a<T) ≤
      (Fintype.card I:ℝ)*(avg μ g/δ)*exp (-(2*R^2)/((Fintype.card I:ℝ)*B^2)) := by
  have hW := rare_defect_witness μ (fun a => f a<T) (fun a => f a≤T+B) g hg hδ hw
    (fun a i x ha h => by
      have e := hf i (Function.update a i x) a (fun j hj => Function.update_of_ne hj _ _)
      linarith [(abs_le.mp e).2])
  refine hW.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by positivity) (div_nonneg (Probe.nonneg μ hg) hδ.le)))
  have hneg : avg (iid μ I) (fun a => -f a) = -avg (iid μ I) f := by
    simpa using Probe.scale (iid μ I) (-1) f
  let F := fun a : I → X => -f a
  have e := Response.SATGraph.iid_tail μ F
    (fun i x y h => by
      change |-f x - (-f y)| ≤ B
      rw [show -f x - (-f y) = -(f x-f y) by ring,abs_neg]
      exact hf i x y h) hB hR hI
  apply le_trans _ e
  unfold probOf
  apply Probe.mono
  intro a
  split
  · rename_i ha
    have he : avg (iid μ I) F + R ≤ F a := by
      change avg (iid μ I) (fun a => -f a)+R ≤ -f a
      rw [hneg]
      linarith
    simp [he]
  · split <;> norm_num

end Response.ERLower

#print axioms Response.ERLower.rare_witness_lower_tail
