module

public import RemovalTerminalLawEarlyTrackingNormalizedUniform
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- Actual rooted arm extensions, of a wedge by one incident offer.
These two counts are the two different rooted four-vertex geometries, with
the possible same-three-vertices completion counted explicitly below. -/
noncomputable def rootedArmIncidence₁ (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (e : Edge) : ℝ :=
  ∑ t ∈ allPairWedges T g e,
    (ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₁ e t):ℝ)

noncomputable def rootedArmIncidence₂ (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (e : Edge) : ℝ :=
  ∑ t ∈ allPairWedges T g e,
    (ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₂ e t):ℝ)

/-- Exact genuine signed input: two arm-extension projections minus the
global mean, and the live shared completion subtracted once. -/
theorem signedArmCorrection_decompose (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (e : Edge) :
    signedArmCorrection T F g e =
      rootedArmIncidence₁ T F g e+rootedArmIncidence₂ T F g e -
      2*((allPairWedges T g e).card:ℝ)*(3*((ordinaryChoices T g F).card:ℝ)/(g.toFinset.card:ℝ)) -
      (((allPairWedges T g e) ∩ (ordinaryChoices T g F)).card:ℝ) := by
  classical
  unfold signedArmCorrection rootedArmIncidence₁ rootedArmIncidence₂
  dsimp only
  let B := allPairWedges T g e
  let A := ordinaryChoices T g F
  let c := 3*(A.card:ℝ)/(g.toFinset.card:ℝ)
  have hterm (t : Offer) :
      ((ordinaryIncidence A (wedgeArm₁ e t):ℝ)-c)+
      ((ordinaryIncidence A (wedgeArm₂ e t):ℝ)-c)-(if t∈A then (1:ℝ) else 0) =
      ((ordinaryIncidence A (wedgeArm₁ e t):ℝ)+
      (ordinaryIncidence A (wedgeArm₂ e t):ℝ))-2*c-(if t∈A then (1:ℝ) else 0) := by ring
  change
    (∑ t ∈ B, (((ordinaryIncidence A (wedgeArm₁ e t):ℝ)-c)+
      ((ordinaryIncidence A (wedgeArm₂ e t):ℝ)-c)-(if t∈A then (1:ℝ) else 0))) = _
  simp_rw [hterm,Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcount : (∑ t ∈ B, if t∈A then (1:ℝ) else 0) = ((B∩A).card:ℝ) := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1
  rw [hcount, Finset.sum_const,nsmul_eq_mul]
  ring

/-- A checkable local extension input. An empirical arm correction cannot
be replaced by unweighted means; exactly the wedge-biased counts occur. -/
theorem signedArmCorrection_of_extension_bounds (T : Finset Offer) (F : Finset Edge)
    (g : Graph) (e : Edge) (Y b₁ b₂ b₀ : ℝ)
    (h₁ : |rootedArmIncidence₁ T F g e - Y*((allPairWedges T g e).card:ℝ)| ≤ b₁)
    (h₂ : |rootedArmIncidence₂ T F g e - Y*((allPairWedges T g e).card:ℝ)| ≤ b₂)
    (h₀ : |3*((ordinaryChoices T g F).card:ℝ)/(g.toFinset.card:ℝ)-Y| ≤ b₀) :
    |signedArmCorrection T F g e| ≤ b₁+b₂+(2*b₀+1)*((allPairWedges T g e).card:ℝ) := by
  classical
  let C := ((allPairWedges T g e).card:ℝ)
  let c := 3*((ordinaryChoices T g F).card:ℝ)/(g.toFinset.card:ℝ)
  let a := rootedArmIncidence₁ T F g e
  let b := rootedArmIncidence₂ T F g e
  let w := (((allPairWedges T g e)∩(ordinaryChoices T g F)).card:ℝ)
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hwb : w≤C := by
    change (((allPairWedges T g e)∩(ordinaryChoices T g F)).card:ℝ) ≤ ((allPairWedges T g e).card:ℝ)
    exact_mod_cast (Finset.card_le_card (Finset.inter_subset_left :
      allPairWedges T g e ∩ ordinaryChoices T g F ⊆ allPairWedges T g e))
  rw [signedArmCorrection_decompose]
  change |a+b-2*C*c-w| ≤ b₁+b₂+(2*b₀+1)*C
  have hcw : |2*C*(c-Y)| ≤ 2*C*b₀ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*C)]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  have h₁' := abs_le.mp h₁
  have h₂' := abs_le.mp h₂
  have h₀' := abs_le.mp hcw
  change -b₁ ≤ a-Y*C ∧ a-Y*C≤b₁ at h₁'
  change -b₂ ≤ b-Y*C ∧ b-Y*C≤b₂ at h₂'
  apply abs_le.mpr
  constructor <;> nlinarith only [h₁'.1,h₁'.2,h₂'.1,h₂'.2,h₀'.1,h₀'.2,hw,hwb]

end JSP960.RemovalTerminalLaw
