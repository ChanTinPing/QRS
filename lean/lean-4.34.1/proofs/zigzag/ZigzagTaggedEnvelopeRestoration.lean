module

public import ZigzagTaggedEnvelope
public import ZigzagTagRestore
@[expose] public section

/-! The single-weight envelope is recovered to relative accuracy when
the actual omitted tagged intensity is small. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def omittedTags (R : ER.Edges n) (b : ℕ) : Finset (Label n b) :=
  (univ \ forcedTags R univ (fun s => inside s.val)) \ univ.filter (retained R)

def omittedTagIntensity (R : ER.Edges n) (θ : EdgeField n) (γ : Label n b → ℝ) : ℝ :=
  ∑ s ∈ omittedTags R b, taggedMarginal R θ (fun t => 1-exp (-γ t)) s

set_option maxHeartbeats 1100000 in
theorem taggedEnvelope_restore (R : ER.Edges n) (θ : EdgeField n) (γ : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ γ s) (hb : 3 ≤ b) :
    taggedEnvelopeMass R θ γ-taggedGraphMass R θ univ γ ≤
      omittedTagIntensity R θ γ*taggedEnvelopeMass R θ γ := by
  let T := (univ : Finset (Label n b)).filter (retained R)
  let F := forcedTags R (univ : Finset (Label n b)) (fun s => inside s.val)
  let U := (univ : Finset (Label n b)) \ F
  let B := omittedTags R b
  let E (s : Label n b) := inside s.val
  let H (S : Finset (Label n b)) := ∑ G, fieldTerm R θ G*tagPenalty S E γ G
  let coeff := exp (-(∑ e ∈ ER.pairs n, θ e)/2)/(Fintype.card (Graph n):ℝ)
  let K := exp (-∑ s ∈ F, γ s)
  have Tsub : T ⊆ U := by
    intro s hs
    refine mem_sdiff.mpr ⟨mem_univ _,fun hf => ?_⟩
    have sub : inside s.val ⊆ R := (mem_filter.mp hf).2
    have h : (inside s.val ∩ R).card ≤ 1 := (mem_filter.mp hs).2
    rw [inter_eq_left.mpr sub,inside_size,(mem_powersetCard.mp s.property).2] at h
    have e := Nat.choose_mono 2 hb
    norm_num at e
    omega
  have dis : Disjoint T B := disjoint_sdiff_self_right
  have TU : T ∪ B = U := by
    change T ∪ (U\T) = U
    rw [union_comm,sdiff_union_of_subset Tsub]
  have base := tagged_field_restore R θ T B dis E γ nn (fun s => inside_subset s.val)
  have TU' : @Max.max _ (letI : DecidableEq (Label n b) := Classical.decEq _; inferInstance) T B = U := by
    apply Eq.trans _ TU
    ext s
    rw [@Finset.mem_union _ (Classical.decEq _),mem_union]
  rw [TU'] at base
  have I : (∑ s ∈ B, (1-exp (-γ s))*∏ e ∈ E s \ R, (1+exp (θ e))⁻¹) = omittedTagIntensity R θ γ := by
    unfold omittedTagIntensity
    refine sum_congr rfl fun s _ => ?_
    unfold taggedMarginal tiltedAbsence
    rw [field_normaliser_tag_ratio _ _ _ (inside_subset s.val)]
  rw [I] at base
  have full : H univ = K*H U := by
    unfold H
    rw [mul_sum]
    refine sum_congr rfl fun G _ => ?_
    have e := tagged_field_forced R θ (univ : Finset (Label n b)) E γ G
    have eqU : @SDiff.sdiff _ (@Finset.instSDiff (Label n b) (Classical.decEq _)) univ F = U := by
      ext s
      rw [@mem_sdiff _ (Classical.decEq _)]
      unfold U
      rw [mem_sdiff]
    change fieldTerm R θ G*tagPenalty univ E γ G =
      K*(fieldTerm R θ G*tagPenalty (@SDiff.sdiff _ (@Finset.instSDiff (Label n b) (Classical.decEq _)) univ F) E γ G) at e
    rw [eqU] at e
    exact e
  have split (S : Finset (Label n b)) : taggedGraphMass R θ S γ = coeff*H S := by
    unfold taggedGraphMass coeff H
    ring
  unfold taggedEnvelopeMass
  rw [split,split,full]
  change K*(coeff*H T)-coeff*(K*H U) ≤ omittedTagIntensity R θ γ*(K*(coeff*H T))
  have nonneg : 0 ≤ K*coeff := by unfold K coeff; positivity
  calc
    _ = (K*coeff)*(H T-H U) := by ring
    _ ≤ (K*coeff)*(omittedTagIntensity R θ γ*H T) := mul_le_mul_of_nonneg_left base nonneg
    _ = _ := by ring

end Response.Zigzag.Replica.FibreRepair
