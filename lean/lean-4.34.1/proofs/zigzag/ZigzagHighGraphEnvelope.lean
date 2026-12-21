module

public import ZigzagTaggedLawFormula
public import ZigzagHighMarkExponent
public import ZigzagActualTopCells
@[expose] public section

/-! Algebra identifying the actual centered two-mark graph envelope
with the local mark exponent and its residual edge correction. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

variable {x b : ℕ}

def highLabelProb (b : ℕ) (β : ℝ) (a : Fin x → Bool × Bool) (side : Bool) (U : Label x b) : ℝ :=
  highTagProb b β a side U.val

def highLabelPenalty (b : ℕ) (β : ℝ) (a : Fin x → Bool × Bool) (side : Bool) (U : Label x b) : ℝ :=
  -log (1-highLabelProb b β a side U)

def highSideField (T : ℝ) (z : Label x b → ℝ) (e : Fin x × Fin x) : ℝ :=
  T-2*fairEdgeIntensity z e

def overlapLabelProb (z₁ z₂ : Label x b → ℝ) (U : Label x b) : ℝ := z₁ U*z₂ U

private theorem fairTagged_union (z₁ z₂ : Label x b → ℝ) (U : Label x b) :
    fairTagged (fun U => z₁ U+z₂ U-z₁ U*z₂ U) U =
      fairTagged z₁ U+fairTagged z₂ U-fairTagged (overlapLabelProb z₁ z₂) U := by
  unfold fairTagged overlapLabelProb
  ring

theorem fairIntensity_union (z₁ z₂ : Label x b → ℝ) :
    fairIntensity (fun U => z₁ U+z₂ U-z₁ U*z₂ U) =
      fairIntensity z₁+fairIntensity z₂-fairIntensity (overlapLabelProb z₁ z₂) := by
  unfold fairIntensity
  simp only [fairTagged_union,sum_sub_distrib,sum_add_distrib]

theorem fairEdgeIntensity_union (z₁ z₂ : Label x b → ℝ) (e : Fin x × Fin x) :
    fairEdgeIntensity (fun U => z₁ U+z₂ U-z₁ U*z₂ U) e =
      fairEdgeIntensity z₁ e+fairEdgeIntensity z₂ e-fairEdgeIntensity (overlapLabelProb z₁ z₂) e := by
  unfold fairEdgeIntensity
  simp only [fairTagged_union,sum_sub_distrib,sum_add_distrib]

def highEdgeRemainder (R : ER.Edges x) (T : ℝ) (z : Label x b → ℝ) : ℝ :=
  (∑ e ∈ R, fairEdgeIntensity z e) - T*(∑ e ∈ ER.pairs x, fairEdgeIntensity z e) +
    (∑ e ∈ ER.pairs x, (fairEdgeIntensity z e)^2)/2

theorem highLabelCrossMass (a : Fin x → Bool × Bool) (β : ℝ) :
    fairIntensity (overlapLabelProb (highLabelProb b β a true) (highLabelProb b β a false)) =
      highTagCrossMass b β a := by
  unfold fairIntensity fairTagged overlapLabelProb highLabelProb highTagCrossMass
  rw [← sum_div]
  congr 1
  rw [← attach_eq_univ]
  exact sum_attach _ (fun U : Finset (Fin x) => highTagProb b β a true U*highTagProb b β a false U)

set_option maxHeartbeats 800000 in
theorem highTaggedEffectiveExponent_pair (P Q : Finset (Block x)) (k : ℕ) (a : Fin x → Bool × Bool)
    (pd : (P : Set (Block x)).PairwiseDisjoint id) (qd : (Q : Set (Block x)).PairwiseDisjoint id)
    (pc : ∀ D ∈ P, D.card ≤ b) (qc : ∀ D ∈ Q, D.card ≤ b) (hb : 2 ≤ b)
    (small : topTilt x k b*(1+4*(b:ℝ)^2) ≤ 1/2) (T : ℝ) :
    let β := topTilt x k b
    let z₁ := highLabelProb b β a true
    let z₂ := highLabelProb b β a false
    let γ₁ := highLabelPenalty b β a true
    let γ₂ := highLabelPenalty b β a false
    let R := internal P ∪ internal Q
    taggedEffectiveExponent R (fun e => highSideField T z₁ e+highSideField T z₂ e) (fun U => γ₁ U+γ₂ U) +
      fairIntensity z₁+fairIntensity z₂ =
      -(R.card:ℝ)*log 2-T*R.card+((ER.pairs x).card:ℝ)*T^2/2+
        highMarkedExponent (topBlocks P b ∪ topBlocks Q b) k b a+
        highEdgeRemainder R T (overlapLabelProb z₁ z₂) := by
  intro β z₁ z₂ γ₁ γ₂ R
  have βn : 0 ≤ β := by unfold β topTilt topPoissonMean; positivity
  have one (s : Bool) (U : Label x b) : 0 < 1-highLabelProb b β a s U := by
    have e := (highTagProb_bounds βn (by omega) (mem_powersetCard.mp U.property).2 a s).2.trans small
    unfold highLabelProb
    linarith only [e]
  have tag (U : Label x b) : 1-exp (-(γ₁ U+γ₂ U)) = z₁ U+z₂ U-z₁ U*z₂ U := by
    unfold γ₁ γ₂ highLabelPenalty
    rw [show -(-log (1-highLabelProb b β a true U)+ -log (1-highLabelProb b β a false U)) =
      log (1-highLabelProb b β a true U)+log (1-highLabelProb b β a false U) by ring,
      exp_add,exp_log (one true U),exp_log (one false U)]
    unfold z₁ z₂
    ring
  let J := fairEdgeIntensity (overlapLabelProb z₁ z₂)
  let θ (e : Fin x × Fin x) := highSideField T z₁ e+highSideField T z₂ e
  have E (e : Fin x × Fin x) : θ e/2+fairEdgeIntensity (fun U => z₁ U+z₂ U-z₁ U*z₂ U) e = T-J e := by
    rw [fairEdgeIntensity_union]
    unfold θ highSideField J
    ring
  have F (e : Fin x × Fin x) : (θ e+2*fairEdgeIntensity (fun U => z₁ U+z₂ U-z₁ U*z₂ U) e)^2 =
      4*T^2-8*T*J e+4*(J e)^2 := by
    have h := E e
    have eq : θ e+2*fairEdgeIntensity (fun U => z₁ U+z₂ U-z₁ U*z₂ U) e = 2*(T-J e) := by linarith
    rw [eq]
    ring
  have forced :
      -(∑ U ∈ forcedTags R univ (fun U => inside U.val), (γ₁ U+γ₂ U)) =
        highForcedLog (topBlocks P b ∪ topBlocks Q b) b β a := by
    have e := forcedTags_pair pd qd pc qc hb
    rw [filter_union] at e
    change (forcedTags R univ (fun U => inside (U : Label x b).val)).image Subtype.val =
      topBlocks P b ∪ topBlocks Q b at e
    unfold highForcedLog
    rw [← e,sum_image]
    · simp only [γ₁,γ₂,highLabelPenalty,highLabelProb]
      rw [← sum_neg_distrib]
      exact sum_congr rfl (fun U _ => by ring)
    · exact fun _ _ _ _ eq => Subtype.ext eq
  unfold taggedEffectiveExponent
  simp_rw [tag]
  rw [fairIntensity_union,sub_eq_add_neg (-(R.card:ℝ)*log 2),forced,highMarkedExponent,← highLabelCrossMass]
  change -(R.card:ℝ)*log 2+highForcedLog (topBlocks P b ∪ topBlocks Q b) b β a -
    (fairIntensity z₁+fairIntensity z₂-fairIntensity (overlapLabelProb z₁ z₂)) -
    (∑ e ∈ R, (θ e/2+fairEdgeIntensity (fun U => z₁ U+z₂ U-z₁ U*z₂ U) e)) +
    (∑ e ∈ ER.pairs x, (θ e+2*fairEdgeIntensity (fun U => z₁ U+z₂ U-z₁ U*z₂ U) e)^2)/8 +
    fairIntensity z₁+fairIntensity z₂ = _
  simp_rw [E,F]
  unfold highEdgeRemainder
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  change _ = -(R.card:ℝ)*log 2 - T*R.card+((ER.pairs x).card:ℝ)*T^2/2+
    (fairIntensity (overlapLabelProb z₁ z₂)+highForcedLog (topBlocks P b ∪ topBlocks Q b) b β a)+
    ((∑ e ∈ R, J e)-T*(∑ e ∈ ER.pairs x, J e)+(∑ e ∈ ER.pairs x, (J e)^2)/2)
  ring

end Response.Zigzag.Replica.FibreRepair
