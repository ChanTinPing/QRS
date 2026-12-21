module

public import ZigzagPosMomCompare
public import ZigzagPosMomScale
@[expose] public section

/-! Deterministic shift of the tag exponent for a one-sided Laplace
test. The field is unchanged and the new edge intensities differ by
at most the contribution of a uniform tag. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b : ℕ}

def probTag (γ : Label x b → ℝ) (U : Label x b) := 1-exp (-γ U)
def edgeCap (x b : ℕ) (z : ℝ) := z*expected x b*(2*(b:ℝ)^2/(x:ℝ)^2)

theorem probTag_shift (γ : Label x b → ℝ) (t : ℝ) (U : Label x b) :
    probTag (fun i => γ i+t) U =
      probTag γ U + (1-exp (-t))*(1-probTag γ U) := by
  simp only [probTag,neg_add,exp_add]
  ring

theorem shift_change {γ : Label x b → ℝ} {t : ℝ} (gn : ∀ s, 0 ≤ γ s) (tn : 0 ≤ t)
    (U : Label x b) :
    |probTag (fun i => γ i+t) U - probTag γ U| ≤ t := by
  rw [probTag_shift,add_sub_cancel_left,probTag,sub_sub_cancel]
  have a : 0 ≤ 1-exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  rw [abs_of_nonneg (mul_nonneg a (exp_pos _).le)]
  exact (mul_le_of_le_one_right a (exp_le_one_iff.mpr (neg_nonpos.mpr (gn U)))).trans (tag_discount le_rfl)

theorem shift_intensity (γ : Label x b → ℝ) (t : ℝ) :
    fairIntensity (probTag (fun i => γ i+t)) =
      fairIntensity (probTag γ)+(1-exp (-t))*(expected x b-fairIntensity (probTag γ)) := by
  have m := fairIntensity_const x b 1
  rw [one_mul] at m
  rw [← m]
  unfold fairIntensity fairTagged
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [probTag_shift]
  ring

theorem edgeCap_le {z : Label x b → ℝ} {Z : ℝ} {e : Fin x × Fin x}
    (cap : ∀ U, |z U| ≤ Z) (zn : 0 ≤ Z) (he : e ∈ ER.pairs x) (hb : 2 ≤ b) (hx : b ≤ x) :
    |fairEdgeIntensity z e| ≤ edgeCap x b Z := by
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have x2 : (2:ℝ) ≤ x := by exact_mod_cast hb.trans hx
  have frac : (b:ℝ)*((b:ℝ)-1)/((x:ℝ)*((x:ℝ)-1)) ≤ 2*(b:ℝ)^2/(x:ℝ)^2 := by
    have d : 0 < (x:ℝ)*((x:ℝ)-1) := mul_pos xp (by linarith)
    apply (div_le_div_iff₀ d (sq_pos_of_pos xp)).mpr
    have m := mul_nonneg (show 0 ≤ (x:ℝ)-2 by linarith) (mul_nonneg (sq_nonneg (b:ℝ)) xp.le)
    have m' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sq_nonneg (x:ℝ))
    nlinarith only [m,m']
  exact (fairEdgeIntensity_bound z cap he hb hx).trans
    (mul_le_mul_of_nonneg_left frac (mul_nonneg zn (by unfold expected; positivity)))

theorem shift_edge {γ : Label x b → ℝ} {t : ℝ} (gn : ∀ s, 0 ≤ γ s) (tn : 0 ≤ t)
    {e : Fin x × Fin x} (he : e ∈ ER.pairs x) (hb : 2 ≤ b) (hx : b ≤ x) :
    |fairEdgeIntensity (probTag (fun i => γ i+t)) e - fairEdgeIntensity (probTag γ) e| ≤ edgeCap x b t := by
  have a := edgeCap_le (z:=fun U => probTag (fun i => γ i+t) U - probTag γ U)
    (shift_change gn tn) tn he hb hx
  simpa only [fairEdgeIntensity,fairTagged,sub_div,sum_sub_distrib] using a

#print axioms shift_edge
end CountGate

end Response.Zigzag.Replica.FibreRepair
