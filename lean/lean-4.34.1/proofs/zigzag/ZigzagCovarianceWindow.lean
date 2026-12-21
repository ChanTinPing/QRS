module

public import ZigzagCovarianceBudget
public import ZigzagFairMarginal
@[expose] public section

/-! Uniform reduction of the actual retained covariance to the fair
edge-intensity square. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

private theorem fairNeighborRow_le (z : Label n b → ℝ) {zmax : ℝ}
    (zbound : ∀ s, z s ≤ zmax) (zp : 0 ≤ zmax) (cut : ℕ) (s : Label n b)
    (row : ∑ t ∈ overlapNeighbors cut s, neighborMass s t ≤ pairBudget n b cut) :
    (∑ t ∈ overlapNeighbors cut s, fairTagged z t) ≤ zmax*pairBudget n b cut := by
  refine (sum_le_sum (g:=fun t => zmax*neighborMass s t) fun t _ => ?_).trans ?_
  · unfold fairTagged neighborMass
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((zbound t).trans
      (le_mul_of_one_le_right zp (one_le_pow₀ (by norm_num)))) (by positivity)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left row zp

set_option maxHeartbeats 650000 in
theorem retainedCovarianceError_window {u b : ℕ → ℕ} {a p : ℝ} (h : Peak u b a) {zmax ηmax : ℕ → ℝ}
    (hz : OrderAt u zmax p) (hη : OrderAt u ηmax (-1)) (pneg : p < 0) (phase : a+p < 6/5)
    (close : a+2*p < 1) {C : ℝ} (cp : 0 < C) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (u i)), R ⊆ ER.pairs (u i) → (R.card:ℝ) ≤ C*(u i)*(b i) →
      ∀ D : ℕ, (D:ℝ) ≤ C*(b i) → (∀ v, forcedDegree R v ≤ D) →
      ∀ (θ : EdgeField (u i)) (z : Label (u i) (b i) → ℝ),
        (∀ e ∈ ER.pairs (u i), |θ e| ≤ ηmax i) → (∀ s, 0 ≤ z s ∧ z s ≤ zmax i ∧ z s < 1) →
        (∑ s, ∑ t, retainedCovarianceError R θ z s t) ≤ ε := by
  let W (x : ℝ) (hx : 0 < x) := OrderAt.fixed h.large hx
  have rowSmall := (hz.mul (pairBudget_order (cut:=2) h)).smaller (W 1 zero_lt_one) h.large (by
    norm_num
    rw [add_max,max_lt_iff]
    constructor <;> linarith)
  have etaSmall := (hη.mul (h.small.nat 2)).smaller (W 1 zero_lt_one) h.large (by norm_num)
  have hDiag := ((h.small.nat 2).mul ((h.amount.mul (hz.nat 2)).div h.dyadic)).zero h.large (by norm_num; linarith)
  have hFar := ((h.small.nat 2).mul ((h.amount.mul (hz.nat 2)).mul (pairBudget_order (cut:=3) h))).zero
    h.large (by
      norm_num
      rw [add_max,max_lt_iff]
      constructor <;> linarith)
  have e₈ : 0 < ε/8 := by positivity
  have e₁₆ : 0 < ε/16 := by positivity
  filter_upwards [h.lt,h.big.eventually (eventually_ge_atTop (3:ℝ)),hz.pos,hη.pos,etaSmall,neighborMass_window h,rowSmall,
    hDiag.eventually (gt_mem_nhds e₈),hFar.eventually (gt_mem_nhds e₈),contactError_window h hz hη phase close e₈,
    forcedContactError_window h hz phase C cp e₁₆,denseTagDeficit_window h hz hη phase cp e₁₆,
    retainedPair_window h hz pneg phase close e₈] with
    i bn b3 zp en es rows rr rd rf cwin fwin dwin pwin R legal card D Ds deg θ z field nz
  let g := fairTagged z
  let y := (b i:ℝ)
  let q := (2:ℝ)^((b i).choose 2)
  let Q := ((b i).choose 2:ℝ)
  let M := expected (u i) (b i)*zmax i
  have gn (s : Label (u i) (b i)) : 0 ≤ g s := by unfold g fairTagged; positivity [(nz s).1]
  have gl (s : Label (u i) (b i)) : g s ≤ zmax i/q := div_le_div_of_nonneg_right (nz s).2.1 (by positivity)
  have Mn : 0 ≤ M := by unfold M expected; positivity
  have yn : 0 ≤ y := by unfold y; positivity
  have Qy : 2*Q ≤ y^2 := by unfold Q y; rw [Nat.cast_choose_two]; nlinarith only [yn]
  have Qy' : Q ≤ y^2 := by linarith only [Qy,sq_nonneg y]
  have bq : (b i) ≤ (b i).choose 2 := by
    have bq' : y ≤ Q := by
      unfold Q
      rw [Nat.cast_choose_two]
      change y ≤ y*(y-1)/2
      nlinarith only [mul_nonneg yn (show 0 ≤ y-3 by linarith)]
    unfold y Q at bq'
    exact_mod_cast bq'
  have es' : ηmax i*(2*(b i).choose 2) ≤ 1 := (mul_le_mul_of_nonneg_left Qy en.le).trans es.le
  have mI := fairIntensity_le z (fun t => (nz t).2.1) bn.le zp.le
  have row (cut : ℕ) (s : Label (u i) (b i)) :=
    fairNeighborRow_le z (fun t => (nz t).2.1) zp.le cut s (rows cut s)
  have Cg := cwin R θ z field (fun s => ⟨(nz s).1,(nz s).2.1⟩)
  have Cf := fwin R legal card θ z (ηmax i) en.le es' field nz
  have Cd := dwin R legal card D Ds deg z (fun s => ⟨(nz s).1,(nz s).2.1⟩)
  have Cp := (pwin R θ z (ηmax i) en.le es' field (fun s => ⟨(nz s).1,(nz s).2.1⟩)).2
  have diag : Q*(∑ s, (g s)^2) ≤ ε/8 := by
    have gl' (s : Label (u i) (b i)) : g s ≤ zmax i/(2:ℝ)^(b i) :=
      (gl s).trans (div_le_div_of_nonneg_left zp.le (by positivity) (pow_le_pow_right₀ (by norm_num) bq))
    have ss : (∑ s, (g s)^2) ≤ (zmax i/(2:ℝ)^(b i))*M := by
      refine (sum_le_sum (g:=fun s => (zmax i/(2:ℝ)^(b i))*g s) fun s _ => ?_).trans ?_
      · rw [pow_two]
        exact mul_le_mul_of_nonneg_right (gl' s) (gn s)
      · rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left mI (by positivity)
    refine (mul_le_mul Qy' ss (sum_nonneg fun s _ => sq_nonneg (g s)) (sq_nonneg y)).trans ?_
    refine (le_of_eq ?_).trans rd.le
    unfold M
    ring
  have miss : (∑ s ∈ univ.filter (fun s => ¬ retained R s), ∑ t ∈ overlapNeighbors 2 s, g s*g t) ≤ ε/16 := by
    simp_rw [← mul_sum]
    exact (sum_le_sum fun s _ => mul_le_of_le_one_right (gn s) ((row 2 s).trans rr.le)).trans Cd
  have far : Q*(∑ s, ∑ t ∈ overlapNeighbors 3 s, g s*g t) ≤ ε/8 := by
    let S := pairBudget (u i) (b i) 3
    have Sn : 0 ≤ S := by unfold S pairBudget inner tip base Sharp.tail Sharp.ratio expected; positivity
    have B : (∑ s, ∑ t ∈ overlapNeighbors 3 s, g s*g t) ≤ M*(zmax i*S) := by
      simp_rw [← mul_sum]
      refine (sum_le_sum (g:=fun s => g s*(zmax i*S)) (fun s _ => mul_le_mul_of_nonneg_left (row 3 s) (gn s))).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right mI (mul_nonneg zp.le Sn)
    refine (mul_le_mul Qy' B (sum_nonneg fun s _ => sum_nonneg fun t _ => mul_nonneg (gn s) (gn t))
      (sq_nonneg y)).trans ?_
    refine (le_of_eq ?_).trans rf.le
    unfold M S
    ring
  have H := retainedCovariance_budget R θ z (fun s => (nz s).1) (fun s => (nz s).2.2)
  exact H.trans (by linarith only [diag,Cg,Cf,miss,Cp,far,ep])

end Response.Zigzag.Replica.FibreRepair
