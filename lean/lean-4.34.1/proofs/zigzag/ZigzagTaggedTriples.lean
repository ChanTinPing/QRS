module

public import ZigzagTwoSeedWindow
public import ZigzagTwoSeedRates
@[expose] public section

/-! The connected three-label charge for the actual retained signed-field
law. Every summand uses the exact forced-edge normalizer. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def taggedTriple (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s t u : Label n b) : ℝ :=
  z s*z t*z u*tiltedAbsence R (inside s.val ∪ inside t.val ∪ inside u.val) θ

theorem taggedTriple_eq (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s t u : Label n b) :
    taggedTriple R θ z s t u = taggedPair R θ z s t * tiltedThird R θ z s t u := by
  have pos : 0 < fieldNormaliser (R ∪ (inside s.val ∪ inside t.val)) θ := by
    unfold fieldNormaliser
    exact prod_pos fun _ _ => by positivity
  unfold taggedTriple taggedPair tiltedThird taggedMarginal tiltedAbsence
  rw [← union_assoc]
  field_simp [pos.ne']

def retainedTripleCharge (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) : ℝ :=
  ∑ s ∈ (univ : Finset (Label n b)).filter (retained R),
    ∑ t ∈ (overlapNeighbors 2 s).filter (retained R),
      ∑ u ∈ (thirdNeighbors R s t).filter (fun u => u ≠ s ∧ u ≠ t), taggedTriple R θ z s t u

theorem retainedTripleCharge_le (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax η : ℝ} (zbound : ∀ s, z s ≤ zmax) (hη : 0 ≤ η)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (hb : 0 < b) (hn : b ≤ n) (hzmax : 0 ≤ zmax)
    (small : smallSeedRatio n b ≤ 1) (middle : middleSeedRatio n b ≤ 1)
    (near : nearSeedRatio n b ≤ 1/2)
    (rows : ∀ s : Label n b, ∑ t ∈ overlapNeighbors 2 s, neighborMass s t ≤ pairBudget n b 2) :
    retainedTripleCharge R θ z ≤ (4*exp (η*(2*b.choose 2))*(expected n b*zmax^2)*pairBudget n b 2)*
      (2*exp (η*b.choose 2)*zmax*expected n b*twoSeedSmallBudget n b +
        8*exp (η*b.choose 2)*zmax*exclusiveBudget b) := by
  let C := 2*exp (η*b.choose 2)*zmax*expected n b*twoSeedSmallBudget n b +
    8*exp (η*b.choose 2)*zmax*exclusiveBudget b
  have Cnn : 0 ≤ C := by
    unfold C
    exact add_nonneg (mul_nonneg (by unfold expected; positivity) (twoSeedSmallBudget_nonneg n b))
      (by unfold exclusiveBudget; positivity)
  have pair_nn (s t : Label n b) : 0 ≤ taggedPair R θ z s t := by
    unfold taggedPair tiltedAbsence fieldNormaliser
    positivity [nn s,nn t]
  unfold retainedTripleCharge
  refine (sum_le_sum (g:=fun s => ∑ t ∈ (overlapNeighbors 2 s).filter (retained R), taggedPair R θ z s t*C)
    fun s _ => sum_le_sum fun t _ => ?_).trans ?_
  · simp_rw [taggedTriple_eq, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (pair_nn s t)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ => tiltedThird_nonneg R θ z nn s t u)).trans
      (twoSeedExtension_sum R θ z nn zbound hη field s t hb hn small middle near)
  · simp_rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (taggedPair_sum_le R θ z nn zbound hη field rows) Cnn

/-- Uniform vanishing of the ordered connected three-label charge.
The inequalities on `a` and `p` hold in both tagged phase ranges. -/
theorem retainedTriple_window {u b : ℕ → ℕ} {a p : ℝ} (h : Peak u b a) {zmax : ℕ → ℝ}
    (hz : OrderAt u zmax p) (pneg : p < 0) (phase : a+p < 6/5) (close : a+2*p < 1)
    (triple : 2*a+3*p < 2) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (u i)) (θ : EdgeField (u i)) (z : Label (u i) (b i) → ℝ)
      (η : ℝ), 0 ≤ η → η*(2*(b i).choose 2) ≤ 1 → (∀ e ∈ ER.pairs (u i), |θ e| ≤ η) →
      (∀ s, 0 ≤ z s ∧ z s ≤ zmax i) → retainedTripleCharge R θ z ≤ ε := by
  let C (x : ℝ) (hx : 0 < x) := OrderAt.fixed h.large hx
  let one := C 1 zero_lt_one
  let half := C (1/2) (by norm_num)
  have pair := ((C (4*exp 1) (by positivity)).mul (h.amount.mul (hz.nat 2))).mul (pairBudget_order (cut:=2) h)
  have small := (((C (2*exp 1) (by positivity)).mul hz).mul h.amount).mul (twoSeedSmallBudget_order h)
  have near := ((C (8*exp 1) (by positivity)).mul hz).mul (exclusiveBudget_order h)
  have all := (pair.mul (small.add near h.large)).zero h.large (by
    dsimp [C]
    norm_num
    simp only [← max_add_add_right, add_max,max_lt_iff]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩)
  filter_upwards [neighborMass_window h,h.small.pos,h.lt,hz.pos,
    (smallSeedRatio_order h).smaller one h.large (by norm_num),
    (middleSeedRatio_order h).smaller one h.large (by norm_num),
    (nearSeedRatio_order h).smaller half h.large (by norm_num),
    all.eventually (gt_mem_nhds positive)] with i rows hb hn hz hs hm hr all R θ z η hη ηbound field nn
  have e : exp (η*(2*(b i).choose 2)) ≤ exp 1 := exp_le_exp.mpr ηbound
  have hηQ : 0 ≤ η*((b i).choose 2:ℝ) := mul_nonneg hη (Nat.cast_nonneg _)
  have e' : exp (η*(b i).choose 2) ≤ exp 1 := exp_le_exp.mpr (by nlinarith only [ηbound,hηQ])
  have bn (cut : ℕ) : 0 ≤ pairBudget (u i) (b i) cut := by
    unfold pairBudget inner tip base Sharp.tail Sharp.ratio expected
    positivity
  have nonneg_small := twoSeedSmallBudget_nonneg (u i) (b i)
  have nonneg_near : 0 ≤ exclusiveBudget (b i) := by unfold exclusiveBudget; positivity
  have bound := retainedTripleCharge_le R θ z (fun t => (nn t).1) (fun t => (nn t).2) hη field
    (by exact_mod_cast hb) hn.le hz.le hs.le hm.le hr.le (rows 2)
  refine bound.trans ((mul_le_mul ?_ ?_ ?_ ?_).trans all.le)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num))
      (by unfold expected; positivity)) (bn 2)
  · exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e' (by norm_num)) hz.le) (by unfold expected; positivity)) nonneg_small)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e' (by norm_num)) hz.le)
        nonneg_near)
  · exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by unfold expected; positivity)) nonneg_small)
      (mul_nonneg (by positivity) nonneg_near)
  · exact mul_nonneg (mul_nonneg (by positivity) (by unfold expected; positivity)) (bn 2)

end Response.Zigzag.Replica.FibreRepair
