module

public import ZigzagActualCubeAvoidance
@[expose] public section

/-! Uniform logarithmic avoidance for the actual signed-field retained
weights in the two sparse tagged regimes. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

private theorem taggedMarginal_le (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    {zmax η : ℝ} (zpos : 0 ≤ zmax) (hη : 0 ≤ η) (ηQ : η*(2*b.choose 2) ≤ 1)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (s : Label n b) (ret : retained R s)
    (zs : 0 ≤ z s ∧ z s ≤ zmax) :
    taggedMarginal R θ z s ≤ (2*exp 1)*zmax/(2:ℝ)^(b.choose 2) := by
  have f := tiltedAbsence_le R (inside s.val) θ hη (inside_subset _)
    (fun e he => field e (inside_subset _ he))
  rw [inside_size,(mem_powersetCard.mp s.property).2] at f
  have ηnn : 0 ≤ η*(b.choose 2:ℝ) := mul_nonneg hη (Nat.cast_nonneg _)
  have e : exp (η*b.choose 2) ≤ exp 1 := exp_le_exp.mpr (by nlinarith only [ηQ,ηnn])
  have r : (2:ℝ)^(inside s.val ∩ R).card ≤ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ret
  have bound := mul_le_mul e r (by positivity) (exp_pos 1).le
  unfold taggedMarginal
  refine (mul_le_mul_of_nonneg_left f zs.1).trans ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((mul_le_mul zs.2 bound (by positivity) zpos).trans_eq ?_) (by positivity)
  ring

theorem taggedCube_log_avoidance_window {u b : ℕ → ℕ} {a p : ℝ} (h : Peak u b a) {zmax : ℕ → ℝ}
    (hz : OrderAt u zmax p) (pneg : p < 0) (phase : a+p < 6/5) (close : a+2*p < 1)
    (triple : 2*a+3*p < 2) [∀ i, LinearOrder (Label (u i) (b i))] {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (u i)) (θ : EdgeField (u i)) (z : Label (u i) (b i) → ℝ)
      (η : ℝ), 0 ≤ η → η*(2*(b i).choose 2) ≤ 1 → (∀ e ∈ ER.pairs (u i), |θ e| ≤ η) →
      (∀ s, 0 ≤ z s ∧ z s ≤ zmax i ∧ z s < 1) → ∀ T : Finset (Label (u i) (b i)),
        (∀ s ∈ T, retained R s) →
        |log (oddsProbability (taggedCube R) (taggedCubeOdds θ z) (cubeAvoid (fun t => taggedCubeSupport R {t}) T)) +
          (∑ s ∈ T, taggedMarginal R θ z s) -
          ∑ s ∈ T, ∑ t ∈ taggedEarlier R T s,
            (taggedPair R θ z s t-taggedMarginal R θ z s*taggedMarginal R θ z t)| ≤ ε := by
  let C := 2*exp 1
  have Cn : 0 ≤ C := by unfold C; positivity
  have pBudget := (OrderAt.fixed h.large (show 0 < C by unfold C; positivity)).mul hz
  have pSmall := pBudget.smaller (OrderAt.fixed h.large (show (0:ℝ) < 1/2 by norm_num)) h.large (by simpa using pneg)
  have repeatBudget := ((OrderAt.fixed h.large (show 0 < 2*C*(4*exp 1) by unfold C; positivity)).mul
    (h.amount.mul (hz.nat 3))).mul (pairBudget_order (cut:=2) h)
  have repeatSmall := (repeatBudget.zero h.large (by
    norm_num
    rw [add_max,max_lt_iff]
    constructor <;> linarith)).eventually (gt_mem_nhds (show 0 < ε/3 by positivity))
  have squareBudget := ((OrderAt.fixed h.large (show 0 < 2*C*C by unfold C; positivity)).mul
    ((h.amount.mul (hz.nat 2)).div h.dyadic))
  have squareSmall := (squareBudget.zero h.large (by norm_num; linarith)).eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity))
  filter_upwards [retainedPair_window h hz pneg phase close (show (0:ℝ)<1/2 by norm_num),
    retainedTriple_window h hz pneg phase close triple (show 0<ε/24 by positivity),
    neighborMass_window h,hz.pos,h.big.eventually (eventually_ge_atTop (3:ℝ)),pSmall,repeatSmall,squareSmall] with
    i rwin twin rows hzpos hb ps rs ss R θ z η hη ηbound field zw T ret
  let x := u i
  let B := b i
  let q := (2:ℝ)^(B.choose 2)
  let pmax := C*zmax i
  have nn (s : Label x B) : 0 ≤ z s := (zw s).1
  have zp (s : Label x B) : z s ≤ zmax i := (zw s).2.1
  have strict (s : Label x B) : z s < 1 := (zw s).2.2
  have mnn (s : Label x B) : 0 ≤ taggedMarginal R θ z s := by
    unfold taggedMarginal tiltedAbsence fieldNormaliser
    positivity [nn s]
  have qpos : 0 < q := by unfold q; positivity
  have qp : (1:ℝ) ≤ q := by unfold q; exact one_le_pow₀ (by norm_num)
  have pnn : 0 ≤ pmax := mul_nonneg Cn hzpos.le
  have ml (s : Label x B) (hs : s ∈ T) : taggedMarginal R θ z s ≤ pmax/q :=
    taggedMarginal_le R θ z hzpos.le hη ηbound field s (ret s hs) ⟨nn s,zp s⟩
  have rows' := (rwin R θ z η hη ηbound field (fun s => ⟨nn s,zp s⟩)).1
  have triple' := twin R θ z η hη ηbound field (fun s => ⟨nn s,zp s⟩)
  have main := taggedCube_log_avoidance R θ z nn strict T ret pmax pnn ps.le
    (fun s hs => (ml s hs).trans ((div_le_iff₀ qpos).mpr (le_mul_of_one_le_right pnn qp)))
    (fun s _ => rows' s)
  have pairBound := taggedPair_sum_le R θ z nn zp hη field (rows 2)
  have bn : 0 ≤ pairBudget x B 2 := by unfold pairBudget inner tip base Sharp.tail Sharp.ratio expected; positivity
  have amount : 0 ≤ expected x B := by unfold expected; positivity
  have repeated : 2*pmax*retainedPairCharge R θ z ≤ ε/3 := by
    refine (mul_le_mul_of_nonneg_left pairBound (by positivity)).trans ?_
    have ep := exp_le_exp.mpr ηbound
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ep (by norm_num)) (by positivity)) bn) (by positivity)).trans ?_
    refine (le_of_eq ?_).trans rs.le
    unfold pmax
    ring
  have sumM : (∑ s ∈ T, taggedMarginal R θ z s) ≤ expected x B*pmax := by
    refine (sum_le_sum (fun s hs => ml s hs)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have card : (T.card : ℝ) ≤ x.choose B := by
      rw [← size,← card_univ]
      exact_mod_cast card_le_card (subset_univ T)
    refine (mul_le_mul_of_nonneg_right card (div_nonneg pnn qpos.le)).trans_eq ?_
    unfold expected q
    ring
  have qge : (2:ℝ)^B ≤ q := by
    apply pow_le_pow_right₀ (by norm_num)
    have cb : (B:ℝ) ≤ (B.choose 2:ℝ) := by
      rw [Nat.cast_choose_two]
      nlinarith only [mul_nonneg (show (0:ℝ) ≤ B by positivity) (show (0:ℝ) ≤ B-3 by linarith)]
    exact_mod_cast cb
  have square : 2*(∑ s ∈ T, (taggedMarginal R θ z s)^2) ≤ ε/3 := by
    have sq := sum_le_sum (s:=T) (fun s hs =>
      (le_of_eq (sq (taggedMarginal R θ z s))).trans (mul_le_mul_of_nonneg_left (ml s hs) (mnn s)))
    refine (mul_le_mul_of_nonneg_left sq (by norm_num)).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sumM (div_nonneg pnn qpos.le))
      (by norm_num)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left pnn (by positivity) qge) (mul_nonneg amount pnn)) (by norm_num)).trans ?_
    refine (le_of_eq ?_).trans ss.le
    unfold pmax
    ring
  exact main.trans (by linarith [triple',repeated,square])

end Response.Zigzag.Replica.FibreRepair
