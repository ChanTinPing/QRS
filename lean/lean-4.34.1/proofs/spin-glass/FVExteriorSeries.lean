module

public import ExteriorSeries
public import WeakUniqueness
@[expose] public section

/-!
# Exterior fields of the finite-variance chain

All volumes use one product disorder. We reveal the two exterior rays
alternately. The partial sums are a martingale with square-summable
increments. Their almost sure limit agrees with their mean-square limit.
-/

namespace FVExterior
open MeasureTheory ProbabilityTheory Filter Real GaussianSeries SpinChain
open InfiniteExterior (Ω ray naturalCut coeff)
open scoped NNReal ENNReal Topology
noncomputable section

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

def μ : Measure Ω := Measure.infinitePi fun _ => ν

instance : IsProbabilityMeasure (μ ν) := by unfold μ; infer_instance

variable {ν}

private theorem mean_square {X : ℕ → Ω → ℝ}
    (hX : ∀ k, MemLp (X k) 2 (μ ν)) (hz : ∀ k, (∫ ω, X k ω ∂μ ν) = 0)
    (hi : iIndepFun X (μ ν)) (hs : Summable (fun i => Var[X i; μ ν])) :
    ∃ g : Ω → ℝ, Tendsto (fun n =>
      eLpNorm ((∑ k ∈ Finset.range n, X k) - g) 2 (μ ν)) atTop (𝓝 0) := by
  have h (s : Finset ℕ) : MemLp (∑ i ∈ s, X i) 2 (μ ν) := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum s (fun i _ => hX i)
  let Z (n : ℕ) := (h (Finset.range n)).toLp _
  have hae (n : ℕ) : ⇑(Z n) =ᵐ[μ ν] ∑ k ∈ Finset.range n, X k := MemLp.coeFn_toLp _
  have hsq (s : Finset ℕ) :
      (∫ ω, ((∑ i ∈ s, X i) ω) ^ 2 ∂μ ν) = ∑ i ∈ s, Var[X i; μ ν] := by
    have hv := IndepFun.variance_sum (s := s) (fun i _ => hX i)
      (fun _ _ _ _ hne => hi.indepFun hne)
    have hz' : (∫ ω, (∑ i ∈ s, X i) ω ∂μ ν) = 0 := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
      simp only [hz, Finset.sum_const_zero]
    rw [variance_eq_sub (h s), hz'] at hv
    simpa only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), sub_zero] using hv
  have hd {m n : ℕ} (hm : m ≤ n) :
      dist (Z n) (Z m) ^ 2 =
      (∑ i ∈ Finset.range n, Var[X i; μ ν]) - ∑ i ∈ Finset.range m, Var[X i; μ ν] := by
    have hmn := Finset.range_mono hm
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def,
      ← Finset.sum_sdiff_eq_sub hmn, ← hsq, Finset.sum_sdiff_eq_sub hmn]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (Z n) (Z m), hae n, hae m] with ω hw hn hm'
    simp only [hw, Pi.sub_apply, hn, hm', Real.inner_apply, sq]
  have hc : CauchySeq Z := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨m, h₀⟩ := Metric.cauchySeq_iff'.mp hs.hasSum.tendsto_sum_nat.cauchySeq
      (ε^2) (sq_pos_of_pos he)
    refine ⟨m, fun n hn => ?_⟩
    apply (sq_lt_sq₀ dist_nonneg he.le).mp
    rw [hd hn]
    exact lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.dist_eq] using h₀ n hn)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hg).congr ?_⟩
  exact fun n => eLpNorm_congr_ae ((hae n).sub (EventuallyEq.rfl (f := ⇑g)))
private theorem bounded_l1 {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hi : ∀ n, Integrable (f n) (μ ν))
    (ht : Tendsto (fun n => eLpNorm (f n - g) 2 (μ ν)) atTop (𝓝 0)) :
    ∃ R : ℝ≥0, ∀ n, eLpNorm (f n) 1 (μ ν) ≤ ↑R := by
  have ht' : Tendsto (fun n => eLpNorm (f n - g) 1 (μ ν)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ∞ from ENNReal.zero_lt_top))).exists
  have hg : eLpNorm g 1 (μ ν) < ∞ := calc
    _ = eLpNorm (f n - (f n - g)) 1 (μ ν) := by rw [sub_sub_cancel]
    _ ≤ eLpNorm (f n) 1 (μ ν) + eLpNorm (f n - g) 1 (μ ν) := eLpNorm_sub_le le_rfl
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨(memLp_one_iff_integrable.mpr (hi n)).eLpNorm_lt_top, hn⟩
  obtain ⟨B, hB⟩ := ((ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp ht').bddAbove_range
  refine ⟨B + (eLpNorm g 1 (μ ν)).toNNReal, fun m => ?_⟩
  have hm : eLpNorm (f m - g) 1 (μ ν) < ∞ :=
    (eLpNorm_sub_le le_rfl).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(memLp_one_iff_integrable.mpr (hi m)).eLpNorm_lt_top, hg⟩)
  have hB' : eLpNorm (f m - g) 1 (μ ν) ≤ ↑B := by
    rw [← ENNReal.coe_toNNReal hm.ne]
    exact ENNReal.coe_le_coe.mpr (hB (Set.mem_range_self m))
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal hg.ne]
  exact (show eLpNorm (f m) 1 (μ ν) ≤ eLpNorm (f m - g) 1 (μ ν) + eLpNorm g 1 (μ ν) from
    (by simpa only [sub_add_cancel] using
      (eLpNorm_add_le (μ := (μ ν)) (f := f m - g) (g := g) (p := 1) le_rfl))).trans
        (add_le_add_left hB' _)

private theorem partial_ae {X : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hm : ∀ n, StronglyMeasurable (X n)) (hi : ∀ n, Integrable (X n) (μ ν))
    (hz : ∀ n, (∫ ω, X n ω ∂μ ν) = 0) (hind : iIndepFun X (μ ν))
    (ht : Tendsto (fun n => eLpNorm ((∑ k ∈ Finset.range n, X k) - g) 2 (μ ν)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ ν, Tendsto (fun n => ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 (g ω)) := by
  let f := fun n : ℕ => ∑ k ∈ Finset.range (n+1), X k
  let F := Filtration.natural X hm
  have hf (n : ℕ) : f (n+1) = f n + X (n+1) := Finset.sum_range_succ _ _
  have hfi (n : ℕ) : Integrable (f n) (μ ν) := by
    simpa only [f, ← Finset.sum_apply] using integrable_finsetSum (Finset.range (n+1)) (fun j _ => hi j)
  have hadp : StronglyAdapted F f := by
    intro n
    induction n with
    | zero => simpa [f] using Filtration.stronglyAdapted_natural hm 0
    | succ n ih =>
      rw [hf]
      exact (ih.mono (F.mono (Nat.le_succ n))).add (Filtration.stronglyAdapted_natural hm _)
  have hmart : Martingale f F (μ ν) := by
    refine martingale_of_condExp_sub_eq_zero_nat hadp hfi (fun n => ?_)
    rw [hf, add_sub_cancel_left]
    exact (hind.condExp_natural_ae_eq_of_lt hm (Nat.lt_succ_self n)).trans
      (Eventually.of_forall (fun _ => hz (n+1)))
  have ht' : Tendsto (fun n => eLpNorm (f n - g) 2 (μ ν)) atTop (𝓝 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  obtain ⟨R, hR⟩ := bounded_l1 hfi ht'
  obtain ⟨ns, hns, ha⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ht').exists_seq_tendsto_ae
  have hfin : (⨆ n, eLpNorm (f n) 1 (μ ν)) < ∞ :=
    (iSup_le hR).trans_lt ENNReal.coe_lt_top
  filter_upwards [hmart.submartingale.ae_tendsto_limitProcess hfin, ha] with ω hω hω'
  have he := tendsto_nhds_unique (hω.comp hns.tendsto_atTop) hω'
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [← he]
  simpa only [f, Finset.sum_apply] using hω

private def order (n : ℕ) : Idx := (n / 2, decide (n % 2 = 0))

private theorem order_inj : Function.Injective order := by
  intro m n h
  simp only [order, Prod.mk.injEq, decide_eq_decide] at h
  omega

private theorem order_even (k : ℕ) : order (2*k) = (k, true) := by
  simp [order]

private theorem order_odd (k : ℕ) : order (2*k+1) = (k, false) := by
  simp only [order, Prod.mk.injEq, decide_eq_false_iff_not]
  omega

private theorem sides (f : Idx → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (2*n), f (order j) =
      ∑ k ∈ Finset.range n, (f (k,true) + f (k,false)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, order_even, order_odd, add_assoc]

variable {L : ℕ}

private theorem ray_inj (z : ℤ) (i : Fin L) : Function.Injective (ray z i) := by
  rintro ⟨k,b⟩ ⟨k',b'⟩ h
  cases b <;> cases b' <;> simp [ray] at h ⊢ <;> omega


/-- The left and right partial sums are taken through the same number
of exterior sites. We use a measurable version on the whole sample space. -/
def field (z : ℤ) (σ : ℝ) (i : Fin L) (ω : Ω) :=
  limsup (fun n => naturalCut z σ i n ω) atTop

def project (L : ℕ) (z : ℤ) (σ : ℝ) (ω : Ω) : ChainBoundary.Draw L :=
  (fun e => ω (z + e.1.val, z + e.2.val), fun i => field z σ i ω)

theorem measurable_field (z : ℤ) (σ : ℝ) (i : Fin L) : Measurable (field z σ i) :=
  Measurable.limsup fun _ => by unfold naturalCut; fun_prop

theorem measurable_project (L : ℕ) (z : ℤ) (σ : ℝ) : Measurable (project L z σ) :=
  Measurable.prodMk (Measurable.of_eval (fun _ => measurable_pi_apply _))
    (Measurable.of_eval (measurable_field z σ))

private theorem coeff_sum {σ : ℝ} (hσ : 1/2 < σ) (i : Fin L) :
    Summable (fun p => coeff σ i p ^ 2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa only [tsum_fintype, Fintype.sum_bool, coeff, reduceCtorEq, ↓reduceIte]
    using ChainExterior.square_sum hσ i

set_option maxHeartbeats 700000 in
theorem field_limit (z : ℤ) {σ : ℝ} (hσ : 1/2 < σ) (i : Fin L)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν) :
    (∀ᵐ ω ∂μ ν, Tendsto (fun n => naturalCut z σ i n ω) atTop (𝓝 (field z σ i ω))) ∧
    Tendsto (fun n => eLpNorm (naturalCut z σ i n - field z σ i) 2 (μ ν)) atTop (𝓝 0) := by
  let u := ray z i ∘ order
  let c := coeff σ i ∘ order
  let X := fun k (ω : Ω) => c k * ω (u k)
  have hmX (k : ℕ) : StronglyMeasurable (X k) := by unfold X; fun_prop
  have he (k : ℕ) : MeasurePreserving (fun ω : Ω => ω (u k)) (μ ν) ν :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (fun _ : ℤ × ℤ => ν) _⟩
  have h₂ : MemLp id 2 ν := by
    apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    by_contra hn
    exact hv.ne' (integral_undef hn)
  have hX (k : ℕ) : MemLp (X k) 2 (μ ν) :=
    (h₂.comp_measurePreserving (he k)).const_mul (c k)
  have hz (k : ℕ) : (∫ ω, X k ω ∂μ ν) = 0 := by
    have hk : (∫ ω : Ω, ω (u k) ∂μ ν) = 0 := by
      have hr := integral_map (he k).measurable.aemeasurable
        (show AEStronglyMeasurable (fun x : ℝ => x) ((μ ν).map fun ω : Ω => ω (u k)) by fun_prop)
      rw [(he k).map_eq, hm] at hr
      exact hr.symm
    unfold X
    rw [integral_const_mul, hk, mul_zero]
  have hcoord : iIndepFun (fun (p : ℤ × ℤ) (ω : Ω) => ω p) (μ ν) :=
    iIndepFun_infinitePi (P := fun _ : ℤ × ℤ => ν) (X := fun _ => id)
      (fun _ => measurable_id)
  have hind : iIndepFun X (μ ν) :=
    (hcoord.precomp ((ray_inj z i).comp order_inj)).comp
      (fun k t => c k * t) (by fun_prop)
  have hvar (k : ℕ) : Var[X k; μ ν] = c k ^ 2 * Var[id; ν] := by
    unfold X
    rw [variance_const_mul (c k) (fun ω : Ω => ω (u k))]
    exact congrArg (fun a : ℝ => c k ^ 2 * a) ((he k).variance_fun_comp (f := id) measurable_id.aemeasurable)
  have hs : Summable (fun k => Var[X k; μ ν]) := by
    simp_rw [hvar]
    exact ((coeff_sum hσ i).comp_injective order_inj).mul_right _
  obtain ⟨g, hg⟩ := mean_square hX hz hind hs
  have ha := partial_ae hmX (fun k => (hX k).integrable (by norm_num)) hz hind hg
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have heq (n : ℕ) : (∑ k ∈ Finset.range (2*n), X k) = naturalCut z σ i n := by
    funext ω
    rw [Finset.sum_apply]
    exact sides (fun p => coeff σ i p * ω (ray z i p)) n
  have htg : ∀ᵐ ω ∂μ ν, Tendsto (fun n => naturalCut z σ i n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [ha] with ω hω
    apply (hω.comp ht).congr
    intro n
    simpa only [Function.comp_apply, Finset.sum_apply] using congrFun (heq n) ω
  have hvf : field z σ i =ᵐ[μ ν] g := htg.mono fun _ h => h.limsup_eq
  refine ⟨?_, (hg.comp ht).congr ?_⟩
  · filter_upwards [htg, hvf] with ω h h'
    rwa [h']
  · intro n
    simp only [Function.comp_apply, heq]
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hvf.symm)

/-- All intervals and all sites share a single full-measure set at a
fixed decay exponent. -/
theorem all_exteriors_ae {σ : ℝ} (hσ : 1/2 < σ)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν) :
    ∀ᵐ ω ∂μ ν, ∀ (L : ℕ) (z : ℤ) (i : Fin L),
      Tendsto (fun n => naturalCut z σ i n ω) atTop (𝓝 ((project L z σ ω).2 i)) :=
  ae_all_iff.mpr fun _ => ae_all_iff.mpr fun z => ae_all_iff.mpr fun i =>
    (field_limit z hσ i hm hv).1

end
end FVExterior
