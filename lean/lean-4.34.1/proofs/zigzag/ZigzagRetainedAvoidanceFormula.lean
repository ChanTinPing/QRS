module

public import ZigzagCovarianceWindow
public import ZigzagActualAvoidanceWindow
@[expose] public section

/-! The tagged avoidance exponent for the actual retained family, in
the edge-intensity form of VII (4) and X (1). -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

private theorem covarianceRetained_sum [LinearOrder (Label n b)] (R : ER.Edges n) (θ : EdgeField n)
    (z : Label n b → ℝ) :
    (∑ s, ∑ t, covarianceRetained R θ z s t) =
      2*(∑ s ∈ univ.filter (retained R), ∑ t ∈ taggedEarlier R (univ.filter (retained R)) s,
        taggedCovariance R θ z s t) := by
  let T := (univ : Finset (Label n b)).filter (retained R)
  let m := taggedCovariance R θ z
  rw [taggedCovariance_sum_symm]
  have alg (x : ℝ) : 2*(x/2) = x := by ring
  rw [alg]
  unfold covarianceRetained
  change (∑ s, ∑ t, if s ≠ t ∧ retained R s ∧ retained R t then m s t else 0) =
    ∑ s ∈ T, ∑ t ∈ @Finset.erase (Label n b) LinearOrder.toDecidableEq T s, m s t
  conv_rhs => unfold T; rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : retained R s
  · simp only [h,ite_true,true_and]
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    rw [@mem_erase (Label n b) LinearOrder.toDecidableEq]
    simp only [mem_filter,mem_univ,true_and]
    tauto
  · simp [h]

set_option maxHeartbeats 600000 in
theorem taggedRetained_avoidance_formula {u b : ℕ → ℕ} {a p : ℝ} (h : Peak u b a) {zmax ηmax : ℕ → ℝ}
    (hz : OrderAt u zmax p) (hη : OrderAt u ηmax (-1)) (pneg : p < 0) (phase : a+p < 6/5)
    (close : a+2*p < 1) (triple : 2*a+3*p < 2) {C : ℝ} (cp : 0 < C) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (u i)), R ⊆ ER.pairs (u i) → (R.card:ℝ) ≤ C*(u i)*(b i) →
      ∀ D : ℕ, (D:ℝ) ≤ C*(b i) → (∀ v, forcedDegree R v ≤ D) →
      ∀ (θ : EdgeField (u i)) (z : Label (u i) (b i) → ℝ),
        (∀ e ∈ ER.pairs (u i), |θ e| ≤ ηmax i) → (∀ s, 0 ≤ z s ∧ z s ≤ zmax i ∧ z s < 1) →
        |log (oddsProbability (taggedCube R) (taggedCubeOdds θ z)
            (cubeAvoid (fun t => taggedCubeSupport R {t}) (univ.filter (retained R)))) -
          (-fairIntensity z+(∑ e ∈ ER.pairs (u i), θ e*fairEdgeIntensity z e)/2-
            (∑ e ∈ R, fairEdgeIntensity z e)+(∑ e ∈ ER.pairs (u i), (fairEdgeIntensity z e)^2)/2)| ≤ ε := by
  let _ : ∀ i, LinearOrder (Label (u i) (b i)) := fun i =>
    LinearOrder.lift' (Fintype.equivFin (Label (u i) (b i))) (Fintype.equivFin _).injective
  have e₃ : 0 < ε/3 := by positivity
  have small := (hη.mul (h.small.nat 2)).smaller (OrderAt.fixed h.large zero_lt_one) h.large (by norm_num)
  filter_upwards [retainedCovarianceError_window h hz hη pneg phase close cp e₃,
    taggedCube_log_avoidance_window h hz pneg phase close triple e₃,
    retained_intensity_window h hz hη phase cp e₃,hη.pos,small] with
    i wc wa wi en ss R legal card D ds dg θ z field nn
  let T := (univ : Finset (Label (u i) (b i))).filter (retained R)
  let m := taggedMarginal R θ z
  let V := ∑ s ∈ T, ∑ t ∈ taggedEarlier R T s, taggedCovariance R θ z s t
  let U := ∑ e ∈ ER.pairs (u i), (fairEdgeIntensity z e)^2
  let J := fairIntensity z-(∑ e ∈ ER.pairs (u i), θ e*fairEdgeIntensity z e)/2+∑ e ∈ R, fairEdgeIntensity z e
  let L := log (oddsProbability (taggedCube R) (taggedCubeOdds θ z) (cubeAvoid (fun t => taggedCubeSupport R {t}) T))
  have et : 2*((b i).choose 2:ℝ) ≤ (b i:ℝ)^2 := by
    rw [Nat.cast_choose_two]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) (b i)]
  have ha := wa R θ z (ηmax i) en.le ((mul_le_mul_of_nonneg_left et en.le).trans ss.le)
    field nn T (fun s hs => (mem_filter.mp hs).2)
  change |L+(∑ s ∈ T, m s)-V| ≤ ε/3 at ha
  have hi := wi R legal card D ds dg θ z field (fun s => ⟨(nn s).1,(nn s).2.1⟩)
  change |(∑ s ∈ T, m s)-J| ≤ ε/3 at hi
  have hc : |2*V-U| ≤ ε/3 := by
    rw [← covarianceRetained_sum R θ z]
    unfold U
    rw [fairEdgeIntensity_square,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun s _ => ?_)).trans (wc R legal card D ds dg θ z field nn))
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hc' : |V-U/2| ≤ ε/3 := by
    have H := hc.trans (show ε/3 ≤ 2*(ε/3) by linarith)
    rw [show 2*V-U = 2*(V-U/2) by ring,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at H
    linarith only [H]
  have e : -fairIntensity z+(∑ e ∈ ER.pairs (u i), θ e*fairEdgeIntensity z e)/2-
      (∑ e ∈ R, fairEdgeIntensity z e)+(∑ e ∈ ER.pairs (u i), (fairEdgeIntensity z e)^2)/2 = -J+U/2 := by
    unfold J U
    ring
  rw [e]
  change |L-(-J+U/2)| ≤ ε
  rw [show L-(-J+U/2) = (L+(∑ s ∈ T, m s)-V)-((∑ s ∈ T, m s)-J)+(V-U/2) by ring]
  have local_err : |(L+(∑ s ∈ T, m s)-V)-((∑ s ∈ T, m s)-J)| ≤ ε/3+ε/3 := by
    rw [sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    exact add_le_add ha hi
  exact (abs_add_le ..).trans ((add_le_add local_err hc').trans_eq (by ring))

end Response.Zigzag.Replica.FibreRepair
