module

public import ZigzagRetainedAvoidanceFormula
public import ZigzagPlacementForcedGraph
@[expose] public section

/-! The actual centered graph weight with the fully forced tags factored
out. Its retained envelope is pointwise valid for any legal forcing. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def taggedGraphMass (R : ER.Edges n) (θ : EdgeField n) (T : Finset (Label n b)) (γ : Label n b → ℝ) : ℝ :=
  exp (-(∑ e ∈ ER.pairs n, θ e)/2) * (∑ G, fieldTerm R θ G*tagPenalty T (fun s => inside s.val) γ G) /
    (Fintype.card (Graph n):ℝ)

def taggedEnvelopeMass (R : ER.Edges n) (θ : EdgeField n) (γ : Label n b → ℝ) : ℝ :=
  exp (-∑ s ∈ forcedTags R univ (fun s => inside s.val), γ s) *
    taggedGraphMass R θ (univ.filter (retained R)) γ

theorem taggedEnvelopeMass_le (R : ER.Edges n) (θ : EdgeField n) (γ : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ γ s) (hb : 3 ≤ b) :
    taggedGraphMass R θ univ γ ≤ taggedEnvelopeMass R θ γ := by
  have eq : genericTags R (univ : Finset (Label n b)) (fun s => inside s.val) = univ.filter (retained R) := by
    ext s
    simp only [genericTags,forcedTags,mem_filter,mem_univ,true_and,retained]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    refine (@mem_sdiff _ (Classical.decEq _) _ _ _).mpr ⟨mem_univ _,fun hs => ?_⟩
    have sub := (mem_filter.mp hs).2
    rw [inter_eq_left.mpr sub,inside_size,(mem_powersetCard.mp s.property).2] at h
    have e := Nat.choose_mono 2 hb
    norm_num at e
    omega
  have h := sum_le_sum (fun G (_ : G ∈ univ) => tagged_field_envelope R θ (univ : Finset (Label n b))
    (fun s => inside s.val) γ nn G)
  simp only [eq,← mul_sum] at h
  unfold taggedEnvelopeMass taggedGraphMass
  rw [← mul_div_assoc,← mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (exp_pos _).le) (by positivity)

theorem taggedEnvelopeMass_log (R : ER.Edges n) (θ : EdgeField n) (γ : Label n b → ℝ) (nn : ∀ s, 0 ≤ γ s) :
    log (taggedEnvelopeMass R θ γ) =
      -(∑ s ∈ forcedTags R univ (fun s => inside s.val), γ s)+log (centeredFieldMass R θ)+
      log (oddsProbability (taggedCube R) (taggedCubeOdds θ (fun s => 1-exp (-γ s)))
        (cubeAvoid (fun t => taggedCubeSupport R {t}) (univ.filter (retained R)))) := by
  let z (s : Label n b) := 1-exp (-γ s)
  let T := (univ : Finset (Label n b)).filter (retained R)
  let W := oddsProbability (taggedCube R) (taggedCubeOdds θ z) (cubeAvoid (fun t => taggedCubeSupport R {t}) T)
  let C := centeredFieldMass R θ
  have hn : ∀ s, 0 ≤ z s := fun s => sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (nn s)))
  have lt : ∀ s, z s < 1 := fun s => sub_lt_self _ (exp_pos _)
  have pw : 0 < W := oddsProbability_avoid_positive _ _ (taggedCubeOdds_nonneg θ z hn lt) _ _
    (fun s _ => taggedCubeSupport_nonempty R s)
  have fn : 0 < fieldNormaliser R θ := by unfold fieldNormaliser; exact prod_pos fun _ _ => by positivity
  have cp : 0 < C := by unfold C centeredFieldMass; positivity
  have mass : taggedGraphMass R θ T γ = C*W := by
    unfold W C
    rw [taggedCube_avoidLaw R θ T γ nn]
    unfold taggedGraphMass centeredFieldMass
    field_simp [fn.ne']
  unfold taggedEnvelopeMass
  rw [mass,log_mul (exp_pos _).ne' (mul_pos cp pw).ne',log_mul cp.ne' pw.ne',log_exp]
  ring

end Response.Zigzag.Replica.FibreRepair
