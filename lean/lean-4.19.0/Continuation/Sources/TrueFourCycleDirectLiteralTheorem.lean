module

public import TrueFourCycleDirectLiteralAggregate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly Filter
open scoped BigOperators Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeDirectGlobalCoefficient (c C : ℝ) : ℝ :=
  ∑ l : Fin 5,
    (192*C^(l.val-1)*c^(4-l.val)+4*directDirtySeriesConst c l.val+
      12*81*1521*3^(l.val+2)*c^(4-l.val)+76)

def nativeDirectRateEnvelope (n : ℕ) : ℝ :=
  (n:ℝ)^(3/2-1/10000000000:ℝ)*Real.log (3*(n:ℝ))+
   (n:ℝ)^(71/50:ℝ)+(n:ℝ)^(21/20:ℝ)+(n:ℝ)^(-12:ℝ)

private theorem direct_global_rate_envelope (n : ℕ) (hn : 1≤n)
    (c C : ℝ) (hc : 0≤c) (hC : 0≤C) :
    directGlobalRate n c C ≤ nativeDirectGlobalCoefficient c C*nativeDirectRateEnvelope n := by
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hRate : directGlobalRate n c C =
      ∑ l : Fin 5, ((192*C^(l.val-1)*c^(4-l.val))*(n:ℝ)^(3/2-1/10000000000:ℝ)*Real.log (3*(n:ℝ))+
        (4*directDirtySeriesConst c l.val)*(n:ℝ)^(21/20:ℝ)+
        (12*81*1521*3^(l.val+2)*c^(4-l.val))*(n:ℝ)^(71/50:ℝ)+76*(n:ℝ)^(-12:ℝ)) := rfl
  unfold nativeDirectGlobalCoefficient
  rw [hRate,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l _
  let a := (192:ℝ)*C^(l.val-1)*c^(4-l.val)
  let b := 4*directDirtySeriesConst c l.val
  let d := (12*81*1521:ℝ)*3^(l.val+2)*c^(4-l.val)
  let e := (76:ℝ)
  let X := (n:ℝ)^(3/2-1/10000000000:ℝ)*Real.log (3*(n:ℝ))
  let Y := (n:ℝ)^(21/20:ℝ)
  let Z := (n:ℝ)^(71/50:ℝ)
  let W := (n:ℝ)^(-12:ℝ)
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b,directDirtySeriesConst]; positivity
  have hd : 0≤d := by dsimp [d]; positivity
  have he : 0≤e := by dsimp [e]; positivity
  have hX : 0≤X := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.log_nonneg (by linarith))
  have hY : 0≤Y := by dsimp [Y]; positivity
  have hZ : 0≤Z := by dsimp [Z]; positivity
  have hW : 0≤W := by dsimp [W]; positivity
  change a*(n:ℝ)^(3/2-1/10000000000:ℝ)*Real.log (3*(n:ℝ))+b*Y+d*Z+e*W≤_
  rw [mul_assoc a ((n:ℝ)^(3/2-1/10000000000:ℝ)) (Real.log (3*(n:ℝ)))]
  change a*X+b*Y+d*Z+e*W≤(a+b+d+e)*(X+Z+Y+W)
  have h₁ := mul_le_mul_of_nonneg_left (show X≤X+Z+Y+W by linarith) ha
  have h₂ := mul_le_mul_of_nonneg_left (show Y≤X+Z+Y+W by linarith) hb
  have h₃ := mul_le_mul_of_nonneg_left (show Z≤X+Z+Y+W by linarith) hd
  have h₄ := mul_le_mul_of_nonneg_left (show W≤X+Z+Y+W by linarith) he
  nlinarith only [h₁,h₂,h₃,h₄]

/-- Actual original-law independent-product debt, not a formal
anonymous observable: the measured marginals and correct complete
physical roster masks are hard-wired in nativeDirectLiteralProductDebt.
The density parameters below are just deterministic envelope choices;
all analytic/stochastic prices come from the real accepted prefix. -/
theorem native_960_late_independent_literal_charge_small
    (p b : ℕ→ℝ) (c C ε : ℝ) (hc : 0≤c) (hC : 0≤C) (hε : 0<ε)
    (hp0 : ∀ n,0≤p n ∧ 0≤b n)
    (hpb : ∀ᶠ n : ℕ in atTop,0≤p n ∧ p n≤1 ∧ p n≤c*(n:ℝ)^(-(1:ℝ)/2) ∧
      0≤b n ∧ b n≤1 ∧ b n≤C*benchmark (lowerCommonD n) 1 ∧ max (p n) (directClipU n)≤b n) :
    Tendsto (fun n : ℕ=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)<(∑ v : DirectFourLabels n,directActualFiniteCharge n v h (p n) (b n))))) atTop (𝓝 0) := by
  classical
  let K := 256*nativeDirectGlobalCoefficient c C
  apply native_direct_debt_from_explicit_rates _ K ε hε
  · intro n h
    by_cases hg : 0≤p n ∧ 0≤b n
    · exact Finset.sum_nonneg (fun v _=>direct_literal_finite_charge_nonneg n v h _ _ hg.1 hg.2)
    · -- The abstract Markov helper requires nonnegativity at finite exceptional indices.
      exact Finset.sum_nonneg (fun v _=>direct_literal_finite_charge_nonneg n v h _ _ (hp0 n).1 (hp0 n).2)
  · have hp : ∀ᶠ n : ℕ in atTop,0≤p n ∧ p n≤1 ∧ p n≤c*(n:ℝ)^(-(1:ℝ)/2) ∧
        0≤b n ∧ b n≤1 ∧ b n≤C*benchmark (lowerCommonD n) 1 :=
      hpb.mono fun n h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
    filter_upwards [eventually_direct_literal_cell_aggregate p b c C hc hC hp,hpb,
      eventually_ge_atTop (1:ℕ)] with n hCell hP hn
    let N := (n:ℝ)
    let D := fun h=>∑ v : DirectFourLabels n,directActualFiniteCharge n v h (p n) (b n)
    let B := 4*directGlobalRate n c C/N^4
    have hN : 0<N := by dsimp only [N]; exact_mod_cast (show 0<n by omega)
    have hB : 0≤B := div_nonneg (mul_nonneg (by norm_num)
      (direct_global_rate_nonnegative n hn c C hc hC)) (pow_nonneg hN.le _)
    have hF (h : PrefixTrace (lowerCommonSteps n)) :
        D h ≤ ∑ v : DirectFourLabels n,directActualFiniteCharge n v h (p n) (b n) :=
      le_rfl
    have hT := native_direct_literal_expected_cells n D
      (fun v _ h=>directActualFiniteCharge n v h (p n) (b n)) B hB
      (fun v _ h=>direct_literal_finite_charge_nonneg n v h _ _ hP.1 hP.2.2.2.1)
      (fun h _=>hF h)
      (by
        intro v S hS
        change directNativeStoppedSeedMean n (directNamedRoots v) S _≤B
        exact (le_div_iff₀ (pow_pos hN _)).mpr (by simpa [mul_comm] using hCell v S hS))
    change nativeDirectGoodMean
      (fun n h=>∑ v : DirectFourLabels n,directActualFiniteCharge n v h (p n) (b n)) n≤_
    refine hT.trans ?_
    have hEq : 64*N^4*B=256*directGlobalRate n c C := by
      unfold B
      field_simp [hN.ne']
      ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left (direct_global_rate_envelope n hn c C hc hC)
      (by norm_num)).trans_eq (by unfold K nativeDirectRateEnvelope; ring)

theorem direct_charge_monotone_in_center_envelope (n : ℕ) (v : DirectFourLabels n)
    (h : PrefixTrace (lowerCommonSteps n)) (p P b : ℝ)
    (hp : 0≤p) (hP : p≤P) (hb : 0≤b) :
    directActualFiniteCharge n v h p b≤directActualFiniteCharge n v h P b := by
  classical
  have hd (j : Fin 4) : 0≤directPairPay n v j h :=
    add_nonneg (direct_enabled_residual_nonneg _ _ _ _ _) (direct_enabled_residual_nonneg _ _ _ _ _)
  have hn (j : Fin 4) : 0≤directBackgroundPay n v j h :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hc (j : Fin 4) : 0≤directPositiveClip n v j h := le_max_left _ _
  have hS : 0≤∑ j,if directActualLiveRims n v h j then
      directPairPay n v j h+directBackgroundPay n v j h else 0 := by
    apply Finset.sum_nonneg
    intro j _
    split
    · exact add_nonneg (hd j) (hn j)
    · exact le_rfl
  have hT : 0≤∑ j,if directActualLiveRims n v h j then
      2*directPositiveClip n v j h+directBackgroundPay n v j h else 0 := by
    apply Finset.sum_nonneg
    intro j _
    split
    · linarith [hc j,hn j]
    · exact le_rfl
  unfold directActualFiniteCharge
  dsimp only
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ hS
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hP _) (pow_nonneg hb _)
  · split
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hP _) hT
    · exact le_rfl

/-- Uniform in the *realized* center. This is stronger than assigning a
deterministic center or conditioning it on the prefix: on a good
observed cutoff no admissible realization, even one computed from
later clocks, can exceed the threshold except on this prefix event. -/
theorem native_960_late_independent_literal_product_small
    (P b : ℕ→ℝ) (c C ε : ℝ) (hc : 0≤c) (hC : 0≤C) (hε : 0<ε)
    (hp0 : ∀ n,0≤P n ∧ 0≤b n)
    (hpb : ∀ᶠ n : ℕ in atTop,0≤P n ∧ P n≤1 ∧ P n≤c*(n:ℝ)^(-(1:ℝ)/2) ∧
      0≤b n ∧ b n≤1 ∧ b n≤C*benchmark (lowerCommonD n) 1 ∧ max (P n) (directClipU n)≤b n) :
    Tendsto (fun n : ℕ=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun h=>decide (∃ p∈Set.Icc 0 (P n),
        ε*(n:ℝ)^(3/2:ℝ)<nativeDirectLiteralProductDebt n p h))) atTop (𝓝 0) := by
  classical
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (native_960_late_independent_literal_charge_small P b c C ε hc hC hε hp0 hpb)
  · apply Filter.Eventually.of_forall
    intro n
    unfold prob
    exact Finset.sum_nonneg (fun h hh=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg h hh)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [hpb,native_terminal_integer_bounds] with n hP hNum
    apply prob_mono_on
    intro h _ hf
    obtain ⟨q,hq,hF⟩ := of_decide_eq_true hf
    have hU : 0≤directClipU n := by
      have hC := (benchmark_pos (show 0≤lowerCommonD n from (by norm_num : (0:ℝ)≤1).trans hNum.1)
        (by norm_num : (0:ℝ) ≤ 1)).le
      unfold directClipU
      positivity
    apply decide_eq_true
    refine hF.trans_le ((native_direct_literal_product_dominated n q (b n) hq.1
      (hq.2.trans hP.2.1) hU ((max_le_max_right _ hq.2).trans hP.2.2.2.2.2.2) h).trans ?_)
    apply Finset.sum_le_sum
    intro v _
    exact direct_charge_monotone_in_center_envelope n v h q (P n) (b n) hq.1 hq.2 hP.2.2.2.1

end
end JSP960.TrueFourCycle
