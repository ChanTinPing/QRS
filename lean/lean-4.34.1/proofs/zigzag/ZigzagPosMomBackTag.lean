module

public import ZigzagPosMomBackDrift
@[expose] public section

/-! Distinct copies of the marks on a common placement. Removing
one uniform penalty leaves a nonnegative tag law with the required
intensity. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k : ℕ} {P : Finset (Block x)} {T : ℝ} {a : Fin x → Bool × Bool}

def reverseTag (β : ℝ) (γ : Label x b → ℝ) := fun i => γ i-β

theorem rev_bounds {γ : Label x b → ℝ} {β Z : ℝ}
    (n : 0 ≤ β) (sm : β ≤ Z) (bound : ∀ i, β ≤ γ i) (up : ∀ i, probTag γ i ≤ 2*Z) :
    ∀ i, 0 ≤ reverseTag β γ i ∧ probTag (reverseTag β γ) i+β ≤ 3*Z := by
  intro i
  refine ⟨sub_nonneg.mpr (bound i),?_⟩
  have e : probTag (reverseTag β γ) i ≤ probTag γ i := by
    unfold probTag reverseTag
    gcongr
    linarith
  linarith only [e,up i,sm]

theorem rev_intensity (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k)
    (small : zcap x b k ≤ 1/2) (g : Good b k a true) (v : Good b k a false)
    (cross : expected x b*zcap x b k^2 ≤ driftCap x/2) (P : Finset (Block x)) (T : ℝ) :
    let m := markedPair b k P P T a
    let γ := reverseTag (topTilt x k b) m.tag
    (k:ℝ)-driftCap x ≤ fairIntensity (probTag γ) := by
  intro m γ
  let β := topTilt x k b
  let z := overlapLabelProb (probs b k a true) (probs b k a false)
  have c : fairIntensity z ≤ driftCap x/2 :=
    (fairIntensity_le z (fun i => (prod_prob (k:=k) hb a i).2) hx (sq_nonneg _)).trans cross
  obtain ⟨e,d,_⟩ := pair_tag hb small P P T a
  have q : 2*k-driftCap x ≤ fairIntensity (probTag m.tag) := by
    unfold m
    rw [e,fairIntensity_union]
    unfold z at c
    linarith only [c,(abs_le.mp g).1,(abs_le.mp v).1]
  have nn : 0 ≤ fairIntensity (probTag γ) := by
    unfold fairIntensity fairTagged
    exact sum_nonneg fun i _ => div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (sub_nonneg.mpr (d i))))) (by positivity)
  have id : (fun i => γ i+β) = m.tag := by funext i;unfold γ reverseTag β;ring
  have shift := shift_intensity γ β
  rw [id] at shift
  have nn' : 0 ≤ 1-exp (-β) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (tilt_nn ..)))
  have q₁ := mul_le_mul_of_nonneg_left (sub_le_self (expected x b) nn) nn'
  have q₂ := mul_le_mul_of_nonneg_right (tag_discount (le_refl β))
    (show 0 ≤ expected x b by unfold expected; positivity)
  rw [show β*expected x b = k from topTilt_mul_expected hk hx] at q₂
  linarith only [q,shift,q₁,q₂]

#print axioms rev_intensity
end CountGate

end Response.Zigzag.Replica.FibreRepair
