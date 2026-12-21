module

public import ZigzagHighRelativeSparse
@[expose] public section

/-! The common count event in XI. Every omitted successful tag
costs its full penalty. Losing a fixed fraction of a standard
deviation is therefore exponentially unlikely in the weighted
pair, even if the envelope itself has many omitted labels. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace MarkedTerm
variable {n : ℕ} {I : Type} [Fintype I]

def fullHits (E : I → ER.Edges n) (G : Graph n) := ∑ i, Zigzag.miss (E i) G

def keptHits (t : MarkedTerm n I) (E : I → ER.Edges n) (G : Graph n) :=
  ((forcedTags t.forced univ E).card:ℝ) +
    ∑ i ∈ genericTags t.forced univ E, Zigzag.miss (E i) G

def shifted (t : MarkedTerm n I) (z : ℝ) : MarkedTerm n I :=
  {t with tag := fun i => t.tag i+z}

theorem weight_shift (t : MarkedTerm n I) (E : I → ER.Edges n) (z : ℝ) (G : Graph n) :
    (t.shifted z).weight E G = exp (-z*fullHits E G)*t.weight E G := by
  unfold shifted weight fullHits tagPenalty
  simp only [add_mul,sum_add_distrib,← mul_sum,neg_add,exp_add,neg_mul]
  ring

theorem envelope_shift (t : MarkedTerm n I) (E : I → ER.Edges n) (z : ℝ) (G : Graph n) :
    (t.shifted z).envelope E G = exp (-z*t.keptHits E G)*t.envelope E G := by
  unfold shifted envelope keptHits tagPenalty
  simp only [add_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,neg_add,
    sub_eq_add_neg,exp_add,neg_mul,mul_add]
  ring

theorem envelope_nn (t : MarkedTerm n I) (E : I → ER.Edges n) (G : Graph n) :
    0 ≤ t.envelope E G := by
  unfold envelope fieldTerm Zigzag.miss tagPenalty
  split <;> positivity

theorem omitted_discount (t : MarkedTerm n I) (E : I → ER.Edges n)
    {u : ℝ} (lo : ∀ i, u ≤ t.tag i) (G : Graph n) :
    t.weight E G ≤ exp (-u*(fullHits E G-t.keptHits E G))*t.envelope E G := by
  have h := (t.shifted (-u)).weight_le_envelope E
    (fun i => by change 0 ≤ t.tag i + -u; linarith only [lo i]) G
  rw [weight_shift,envelope_shift,neg_neg] at h
  apply (mul_le_mul_iff_right₀ (exp_pos (u*fullHits E G))).mp
  refine h.trans_eq ?_
  rw [← mul_assoc,← exp_add]
  congr 2
  ring

theorem event_discount (t : MarkedTerm n I) (E : I → ER.Edges n)
    {u : ℝ} (un : 0 ≤ u) (lo : ∀ i, u ≤ t.tag i) (cut gap : ℝ) (G : Graph n) :
    (if cut ≤ fullHits E G then t.weight E G else 0) ≤
      ((if cut-gap ≤ t.keptHits E G then 1 else 0)+exp (-u*gap))*t.envelope E G := by
  have pos := t.envelope_nn E G
  split
  · rename_i above
    split
    · exact (t.weight_le_envelope E (fun i => un.trans (lo i)) G).trans
        (le_mul_of_one_le_left pos (le_add_of_nonneg_right (exp_pos _).le))
    · rename_i h
      rw [zero_add]
      refine (t.omitted_discount E lo G).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) pos)
      exact mul_le_mul_of_nonpos_left (by linarith only [above,h]) (neg_nonpos.mpr un)
  split <;> positivity

#print axioms event_discount
end MarkedTerm

end Response.Zigzag.Replica.FibreRepair
