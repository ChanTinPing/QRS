module

public import InfiniteExterior
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.BorelCantelli
@[expose] public section

/-!
# Almost sure identification of the exterior field

Reveal one independent edge at a time, alternating sides. The centered
partial sums form an L¹ bounded martingale by the mean square estimates.
Its pathwise limit agrees with the chosen L² version. Grouping consecutive
edges gives simultaneous left and right truncations at every site.
-/

namespace InfiniteExterior
noncomputable section
open MeasureTheory ProbabilityTheory Filter GaussianSeries
open scoped NNReal ENNReal Topology

private theorem bounded_l1 {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hi : ∀ n, Integrable (f n) μ)
    (ht : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    ∃ R : ℝ≥0, ∀ n, eLpNorm (f n) 1 μ ≤ ↑R := by
  have ht' : Tendsto (fun n => eLpNorm (f n - g) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ∞ from ENNReal.zero_lt_top))).exists
  have hg : eLpNorm g 1 μ < ∞ := calc
    _ = eLpNorm (f n - (f n - g)) 1 μ := by rw [sub_sub_cancel]
    _ ≤ eLpNorm (f n) 1 μ + eLpNorm (f n - g) 1 μ := eLpNorm_sub_le le_rfl
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨(memLp_one_iff_integrable.mpr (hi n)).eLpNorm_lt_top, hn⟩
  obtain ⟨B, hB⟩ := ((ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp ht').bddAbove_range
  refine ⟨B + (eLpNorm g 1 μ).toNNReal, fun m => ?_⟩
  have hm : eLpNorm (f m - g) 1 μ < ∞ :=
    (eLpNorm_sub_le le_rfl).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(memLp_one_iff_integrable.mpr (hi m)).eLpNorm_lt_top, hg⟩)
  have hB' : eLpNorm (f m - g) 1 μ ≤ ↑B := by
    rw [← ENNReal.coe_toNNReal hm.ne]
    exact ENNReal.coe_le_coe.mpr (hB (Set.mem_range_self m))
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal hg.ne]
  exact (show eLpNorm (f m) 1 μ ≤ eLpNorm (f m - g) 1 μ + eLpNorm g 1 μ from
    (by simpa only [sub_add_cancel] using
      (eLpNorm_add_le (μ := μ) (f := f m - g) (g := g) (p := 1) le_rfl))).trans
        (add_le_add_left hB' _)

private theorem partial_ae {X : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hm : ∀ n, StronglyMeasurable (X n)) (hi : ∀ n, Integrable (X n) μ)
    (hz : ∀ n, (∫ ω, X n ω ∂μ) = 0) (hind : iIndepFun X μ)
    (ht : Tendsto (fun n => eLpNorm ((∑ k ∈ Finset.range n, X k) - g) 2 μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 (g ω)) := by
  let f := fun n : ℕ => ∑ k ∈ Finset.range (n+1), X k
  let F := Filtration.natural X hm
  have hf (n : ℕ) : f (n+1) = f n + X (n+1) := Finset.sum_range_succ _ _
  have hfi (n : ℕ) : Integrable (f n) μ := by
    simpa only [f, ← Finset.sum_apply] using integrable_finsetSum (Finset.range (n+1)) (fun j _ => hi j)
  have hadp : StronglyAdapted F f := by
    intro n
    induction n with
    | zero => simpa [f] using Filtration.stronglyAdapted_natural hm 0
    | succ n ih =>
      rw [hf]
      exact (ih.mono (F.mono (Nat.le_succ n))).add (Filtration.stronglyAdapted_natural hm _)
  have hmart : Martingale f F μ := by
    refine martingale_of_condExp_sub_eq_zero_nat hadp hfi (fun n => ?_)
    rw [hf, add_sub_cancel_left]
    exact (hind.condExp_natural_ae_eq_of_lt hm (Nat.lt_succ_self n)).trans
      (Eventually.of_forall (fun _ => hz (n+1)))
  have ht' : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  obtain ⟨R, hR⟩ := bounded_l1 hfi ht'
  obtain ⟨ns, hns, ha⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ht').exists_seq_tendsto_ae
  have hfin : (⨆ n, eLpNorm (f n) 1 μ) < ∞ :=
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

private theorem cut_cofinal :
    Tendsto (fun n => (Finset.range n).image order) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  change ∀ᶠ n in atTop, ∀ p ∈ s, p ∈ (Finset.range n).image order
  apply (eventually_all_finset s).mpr
  rintro ⟨k,b⟩ _
  filter_upwards [eventually_gt_atTop (2*k+1)] with n hn
  cases b
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hn, order_odd k⟩
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (show 2*k < n by omega), order_even k⟩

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

private theorem raw_ae (z : ℤ) {σ : ℝ} (hσ : 1/2 < σ) (i : Fin L) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ k ∈ Finset.range n,
      coeff σ i (order k) * ω (ray z i (order k))) atTop (𝓝 ((project L z σ ω).2 i)) := by
  let u := ray z i ∘ order
  let c := coeff σ i ∘ order
  let X := fun k (ω : Ω) => c k * ω (u k)
  have hm (k : ℕ) : StronglyMeasurable (X k) := by unfold X; fun_prop
  have he (k : ℕ) : MeasurePreserving (fun ω : Ω => ω (u k)) μ (gaussianReal 0 1) :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (fun _ : ℤ × ℤ => gaussianReal 0 1) _⟩
  have hi (k : ℕ) : Integrable (X k) μ :=
    ((memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (he k)).integrable
      (by norm_num) |>.const_mul (c k)
  have hz (k : ℕ) : (∫ ω, X k ω ∂μ) = 0 := by
    have hk : (∫ ω : Ω, ω (u k) ∂μ) = 0 := by
      have hr := integral_map (he k).measurable.aemeasurable
        (show AEStronglyMeasurable (fun x : ℝ => x) (μ.map fun ω : Ω => ω (u k)) by fun_prop)
      rw [(he k).map_eq, integral_id_gaussianReal] at hr
      exact hr.symm
    unfold X
    rw [integral_const_mul, hk, mul_zero]
  have hcoord : iIndepFun (fun (p : ℤ × ℤ) (ω : Ω) => ω p) μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ × ℤ => gaussianReal 0 1) (X := fun _ => id)
      (fun _ => measurable_id)
  have hind : iIndepFun X μ :=
    (hcoord.precomp ((ray_inj z i).comp order_inj)).comp
      (fun k t => c k * t) (by fun_prop)
  refine partial_ae (g := fun ω => (project L z σ ω).2 i) hm hi hz hind ?_
  apply ((exterior_limit z hσ i).comp cut_cofinal).congr
  intro n
  apply congrArg (fun f : Ω → ℝ => eLpNorm f 2 μ)
  funext ω
  simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_image order_inj.injOn]

def naturalCut (z : ℤ) (σ : ℝ) (i : Fin L) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    ((((i.val + 1 + k : ℕ) : ℝ)^(-σ)) * ω (z - 1 - k, z + i.val) +
     (((L - i.val + k : ℕ) : ℝ)^(-σ)) * ω (z + i.val, z + L + k))

theorem exterior_ae (z : ℤ) {σ : ℝ} (hσ : 1/2 < σ) (i : Fin L) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => naturalCut z σ i n ω) atTop (𝓝 ((project L z σ ω).2 i)) := by
  filter_upwards [raw_ae z hσ i] with ω hω
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  apply (hω.comp ht).congr
  intro n
  exact sides (fun p => coeff σ i p * ω (ray z i p)) n

/-- For fixed decay exponent a single full-measure event works for every
interval, including translated and deterministically selected intervals. -/
theorem all_exteriors_ae {σ : ℝ} (hσ : 1/2 < σ) :
    ∀ᵐ ω ∂μ, ∀ (L : ℕ) (z : ℤ) (i : Fin L),
      Tendsto (fun n => naturalCut z σ i n ω) atTop (𝓝 ((project L z σ ω).2 i)) :=
  ae_all_iff.mpr fun _ => ae_all_iff.mpr fun z => ae_all_iff.mpr fun i => exterior_ae z hσ i

end
end InfiniteExterior
