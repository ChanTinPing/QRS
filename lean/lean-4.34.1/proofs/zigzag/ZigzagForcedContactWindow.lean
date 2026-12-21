module

public import ZigzagForcedContactCount
public import ZigzagActualCubeGeometry
@[expose] public section

/-! Retained two-point contacts touching the forced graph have negligible
total covariance and negligible fair weight. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def forcedContactError (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) : ℝ :=
  ∑ s ∈ univ.filter (fun s => retained R s ∧ ¬ Disjoint (inside s.val) R),
    ∑ t ∈ (overlapNeighbors 2 s).filter (fun t => pairOverlap s t = 2 ∧ retained R t),
      |taggedCovariance R θ z s t-fairTagged z s*fairTagged z t|

theorem taggedCovariance_bounds (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (strict : ∀ s, z s < 1) {s t : Label n b} (neq : s ≠ t) :
    0 ≤ taggedCovariance R θ z s t ∧ taggedCovariance R θ z s t ≤ taggedPair R θ z s t := by
  have m (u : Label n b) : 0 ≤ taggedMarginal R θ z u := by
    unfold taggedMarginal tiltedAbsence fieldNormaliser
    positivity [nn u]
  unfold taggedCovariance
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (mul_nonneg (m s) (m t))⟩
  rw [← taggedCube_single R θ z nn strict s,← taggedCube_single R θ z nn strict t,← cubePairMass_tagged R θ z nn strict neq]
  exact oddsProbability_extend_product (taggedCube R) (taggedCubeOdds θ z) (taggedCubeOdds_nonneg θ z nn strict)
    (taggedCubeSupport R {s}) (fun S => taggedCubeSupport R {t} ⊆ S) (fun _ _ sub _ h => h.trans sub)

theorem forcedContactError_le (R : ER.Edges n) (legal : R ⊆ ER.pairs n)
    (θ : EdgeField n) (z : Label n b → ℝ) {zmax η : ℝ}
    (nn : ∀ s, 0 ≤ z s ∧ z s ≤ zmax ∧ z s < 1) (zpos : 0 ≤ zmax) (hη : 0 ≤ η)
    (ηQ : η*(2*b.choose 2) ≤ 1) (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (hb : 2 ≤ b) :
    forcedContactError R θ z ≤ (8*exp 1+1)*(R.card:ℝ)*(b.choose 2:ℝ)*
      ((n-2).choose (b-2)/(2:ℝ)^(b.choose 2)*zmax)^2 := by
  let d := (n-2).choose (b-2)
  let q := (2:ℝ)^(b.choose 2)
  let a := (8*exp 1+1)*(zmax/q)^2
  have ad : 0 ≤ a := by unfold a; positivity
  have each (s t : Label n b) (rs : retained R s) (rt : retained R t) (neq : s ≠ t) (meet : pairOverlap s t = 2) :
      |taggedCovariance R θ z s t-fairTagged z s*fairTagged z t| ≤ a := by
    have cov := taggedCovariance_bounds R θ z (fun u => (nn u).1) (fun u => (nn u).2.2) neq
    have fair : 0 ≤ fairTagged z s*fairTagged z t := by unfold fairTagged; positivity [(nn s).1,(nn t).1]
    have pair := taggedPair_le R θ z (fun u => (nn u).1) hη field rs rt
    rw [neighborMass,meet] at pair
    norm_num at pair
    have H (s : Label n b) : z s/q ≤ zmax/q := div_le_div_of_nonneg_right (nn s).2.1 (by unfold q; positivity)
    have A (s : Label n b) : 0 ≤ z s/q := div_nonneg (nn s).1 (by unfold q; positivity)
    have e : exp (η*(2*b.choose 2)) ≤ exp 1 := exp_le_exp.mpr ηQ
    have pair_bound : taggedPair R θ z s t ≤ (8*exp 1)*(zmax/q)^2 := by
      refine pair.trans ?_
      calc
        _ = (8*exp (η*(2*b.choose 2)))*(z s/q)*(z t/q) := by unfold q; ring
        _ ≤ (8*exp 1)*(zmax/q)*(zmax/q) := by
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left e (by norm_num)) (H s) (A s) (by positivity))
            (H t) (A t) (by positivity)
        _ = _ := by ring
    have f_bound : fairTagged z s*fairTagged z t ≤ (zmax/q)^2 := by
      unfold fairTagged
      rw [pow_two]
      exact mul_le_mul (H s) (H t) (A t) (div_nonneg zpos (by unfold q; positivity))
    have err := abs_add_le (taggedCovariance R θ z s t) (-(fairTagged z s*fairTagged z t))
    rw [← sub_eq_add_neg,abs_neg,abs_of_nonneg cov.1,abs_of_nonneg fair] at err
    exact err.trans ((add_le_add (cov.2.trans pair_bound) f_bound).trans_eq (by unfold a; ring))
  unfold forcedContactError
  let D := (univ : Finset (Label n b)).filter (fun s => retained R s ∧ ¬ Disjoint (inside s.val) R)
  have dc : (D.card:ℝ) ≤ R.card*d := by
    exact_mod_cast (card_le_card (show D ⊆ univ.filter (fun s => ¬ Disjoint (inside s.val) R)
      from fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.2⟩)).trans
      (labels_touch_card R legal hb)
  refine (sum_le_sum (g:=fun _ => (b.choose 2:ℝ)*d*a) fun s hs => ?_).trans ?_
  · refine (sum_le_sum (g:=fun _ => a) fun t ht =>
      each s t (mem_filter.mp hs).2.1 (mem_filter.mp ht).2.2
        (mem_filter.mp (mem_filter.mp ht).1).2.1 (mem_filter.mp ht).2.1).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card (filter_subset _ _)).trans (contact_card s hb)) ad
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right dc (by positivity)).trans_eq ?_
    unfold a d q
    ring

theorem forcedContactError_window {u b : ℕ → ℕ} {a p : ℝ} (h : Peak u b a) {zmax : ℕ → ℝ}
    (hz : OrderAt u zmax p) (phase : a+p < 6/5) (C : ℝ) (cp : 0 < C) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (u i)), R ⊆ ER.pairs (u i) → (R.card:ℝ) ≤ C*(u i)*(b i) →
      ∀ (θ : EdgeField (u i)) (z : Label (u i) (b i) → ℝ) (η : ℝ),
        0 ≤ η → η*(2*(b i).choose 2) ≤ 1 → (∀ e ∈ ER.pairs (u i), |θ e| ≤ η) →
        (∀ s, 0 ≤ z s ∧ z s ≤ zmax i ∧ z s < 1) → forcedContactError R θ z ≤ ε := by
  have A := (OrderAt.fixed h.large (show 0 < (8*exp 1+1)*C*4 by positivity)).mul
    (((h.amount.mul hz).nat 2).mul ((h.small.nat 7).div ((OrderAt.base h.large).nat 3)))
  have AS := (A.zero h.large (by norm_num; linarith)).eventually (gt_mem_nhds positive)
  filter_upwards [h.big.eventually (eventually_ge_atTop (2:ℝ)), h.lt,hz.pos,AS] with
    i b₂ lt zp As R legal card θ z η hη ηQ field nn
  have hb : 2 ≤ b i := by exact_mod_cast b₂
  let x := (u i:ℝ)
  let y := (b i:ℝ)
  let S := expected (u i) (b i)
  let c := ((u i-2).choose (b i-2):ℝ)
  let q := (2:ℝ)^((b i).choose 2)
  have xn : 0 < x := by unfold x; exact_mod_cast (show 0 < u i by omega)
  have yn : 0 ≤ y := by unfold y; positivity
  have pn : 0 ≤ S := by unfold S expected; positivity
  have e : c/q = S*(y*(y-1)/(x*(x-1))) := by
    rw [← incident_choose_ratio hb lt.le]
    unfold S expected c q
    have ne : (u i).choose (b i) ≠ 0 := (Nat.choose_pos lt.le).ne'
    have nr : ((u i).choose (b i):ℝ) ≠ 0 := by exact_mod_cast ne
    field_simp [nr]
  have rat : y*(y-1)/(x*(x-1)) ≤ 2*y^2/x^2 := by
    have hs : 2 ≤ x := by unfold x; exact_mod_cast (show 2 ≤ u i by omega)
    have pos : 0 < x*(x-1) := mul_pos xn (by linarith)
    rw [div_le_div_iff₀ pos (sq_pos_of_pos xn)]
    nlinarith only [mul_nonneg (sq_nonneg y) (mul_nonneg xn.le (show 0 ≤ x-2 by linarith)),mul_nonneg yn (sq_nonneg x)]
  have r₂ : c/q*zmax i ≤ S*zmax i*(2*y^2/x^2) := by
    rw [e]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rat pn) zp.le).trans_eq (by ring)
  have bc : ((b i).choose 2 : ℝ) ≤ y^2 := by
    rw [Nat.cast_choose_two]
    nlinarith only [sq_nonneg y,yn]
  refine (forcedContactError_le R legal θ z nn zp.le hη ηQ field hb).trans ?_
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left card (by positivity)) bc (by positivity) (by positivity))
    (pow_le_pow_left₀ (by unfold c q; positivity) r₂ _) (by unfold c q; positivity) (by positivity)).trans ?_
  refine (le_of_eq ?_).trans As.le
  change (8*exp 1+1)*(C*x*y)*y^2*(S*zmax i*(2*y^2/x^2))^2 = (8*exp 1+1)*C*4*((S*zmax i)^2*(y^7/x^3))
  field_simp [xn.ne']
  ring

end Response.Zigzag.Replica.FibreRepair
