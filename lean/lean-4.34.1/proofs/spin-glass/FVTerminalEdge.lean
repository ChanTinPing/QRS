module

public import FVTerminalThermal
@[expose] public section

/-!
# Averaging the one-edge inequalities

The split at an edge is under the full independent product measure.
An atomless measure only enters the diagonal-null argument.
-/

namespace FVTerminal
noncomputable section
open MeasureTheory Real SpinChain Filter
open scoped Topology

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem withEdge_le {I : Type} [Fintype I] [DecidableEq I]
    (e : I) {f : (I → ℝ) → ℝ} {a : ℝ} (hf : Integrable f (iid ν I))
    (h : ∀ g, (∫ u, f (Function.update g e u) ∂ν) ≤ a) :
    (∫ g, f g ∂iid ν I) ≤ a := by
  let μ : Measure (I → ℝ) := iid ν I
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun _ : I => ν))
    infer_instance
  let T : ((I → ℝ) × ℝ) → (I → ℝ) := fun p => Function.update p.1 e p.2
  have hT : Measurable T := measurable_update' (a := e)
  have hmap : Measure.map T (μ.prod ν) = μ := by
    change Measure.map T (μ.prod ν) = Measure.pi (fun _ : I => ν)
    symm
    refine Measure.pi_eq (μ := fun _ : I => ν) ?_
    intro s hs
    have rect : T ⁻¹' Set.univ.pi s =
        ((↑(Finset.univ.erase e) : Set I).pi s) ×ˢ s e := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, T]
      rw [Set.mem_pi]
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro H
        refine ⟨fun j hj => ?_, ?_⟩
        · simpa only [Function.update_of_ne hj] using H j
        · simpa only [Function.update_self] using H e
      · rintro ⟨H, he⟩ j
        by_cases hj : j = e
        · subst j
          simpa only [Function.update_self] using he
        · simpa only [Function.update_of_ne hj] using H j hj
    rw [Measure.map_apply hT (.univ_pi hs), rect, Measure.prod_prod]
    change (Measure.pi fun _ : I => ν) ((↑(Finset.univ.erase e) : Set I).pi s) * ν (s e) = _
    rw [Measure.pi_pi_finset]
    exact Finset.prod_erase_mul Finset.univ (fun j : I => ν (s j)) (Finset.mem_univ e)
  have mT : MeasurePreserving T (μ.prod ν) μ := ⟨hT,hmap⟩
  have hfm : AEStronglyMeasurable f (Measure.map T (μ.prod ν)) := by
    rw [hmap]
    exact hf.aestronglyMeasurable
  let F : (I → ℝ) × ℝ → ℝ := fun p => f (T p)
  have hfF : Integrable F (μ.prod ν) := mT.integrable_comp_of_integrable hf
  calc
    (∫ g, f g ∂iid ν I) = ∫ g, f g ∂Measure.map T (μ.prod ν) := by rw [hmap]
    _ = ∫ z, F z ∂μ.prod ν := integral_map hT.aemeasurable hfm
    _ = ∫ g, ∫ u, f (Function.update g e u) ∂ν ∂μ := integral_prod F hfF
    _ ≤ ∫ _g, a ∂μ := integral_mono hfF.integral_prod_left (integrable_const a) h
    _ = a := by simp

def kernel (t : ℝ) (p : ℝ × ℝ) : ℝ := 9 / (1 + t * |p.2-p.1|)

private theorem kernel_int (t : ℝ) (ht : 0 ≤ t) : Integrable (kernel t) (ν.prod ν) := by
  refine int_bound (by unfold kernel; fun_prop) 9 fun p => ?_
  unfold kernel
  rw [abs_of_nonneg (by positivity)]
  exact div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))

theorem kernel_limit (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Tendsto (fun t => ∫ p, kernel t p ∂ν.prod ν) atTop (𝓝 0) := by
  have h : ∀ᵐ p : ℝ × ℝ ∂ν.prod ν, p.2 ≠ p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.2 ≠ p.1)
      (measurableSet_eq_fun measurable_snd measurable_fst).compl).mpr
    exact ae_of_all _ fun x => ν.ae_ne x
  have hh : Tendsto (fun t => ∫ p, kernel t p ∂ν.prod ν) atTop
      (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂ν.prod ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 9)
      (Eventually.of_forall fun t => (show Measurable (kernel t) by unfold kernel; fun_prop).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      refine ae_of_all _ fun p => ?_
      unfold kernel
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))
    · filter_upwards [h] with p hp
      have hpos := abs_pos.mpr (sub_ne_zero.mpr hp)
      have hh : Tendsto (fun t : ℝ => 1 + t * |p.2-p.1|) atTop atTop :=
        tendsto_atTop_mono (fun t => le_add_of_nonneg_left zero_le_one)
          (tendsto_id.atTop_mul_const hpos)
      exact hh.const_div_atTop 9
  simpa using hh

theorem gap_uniform {t θ : ℝ} (ht : 0 ≤ t) (hle : t ≤ θ)
    {m : ℝ → ℝ} (hf : Measurable m) (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) :
    (∫ x, gap m x ∂ν) ^ 2 ≤ ∫ p, kernel t p ∂ν.prod ν := by
  have hgp : Integrable (fun p : ℝ × ℝ => gap m p.1 * gap m p.2) (ν.prod ν) := by
    refine int_bound (by unfold gap; fun_prop) 1 fun p => ?_
    have h := gap_range hm p.1
    have h' := gap_range hm p.2
    rw [abs_of_nonneg (mul_nonneg h.1 h'.1)]
    exact (mul_le_of_le_one_right h.1 h'.2).trans h.2
  rw [sq, ← integral_prod_mul]
  refine integral_mono hgp (kernel_int _ ht) fun p => ?_
  exact (gap_pair hm ho (ht.trans hle) p.1 p.2).trans (div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (by gcongr))

variable {L : ℕ} {p : Spin L → ℝ} {β σ : ℝ} {per : Bool}

def loss (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (e : Edge L) (g : Draw L) :=
  1 - corr per β σ p e g ^ 2

def gain (ν : Measure ℝ) (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (e : Edge L) (g : Draw L) :=
  score ν (g e) * corr per β σ p e g

theorem loss_range (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (e : Edge L) (g : Draw L) :
    0 ≤ loss per β σ p e g ∧ loss per β σ p e g ≤ 1 := by
  have h := abs_le.mp (corr_le (per := per) (β := β) (σ := σ) hp hn e g)
  unfold loss
  constructor <;> nlinarith

theorem loss_int (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (e : Edge L) :
    Integrable (loss per β σ p e) (iid ν (Edge L)) := by
  refine int_bound (measurable_const.sub ((measurable_corr _ _ _ _ _).pow_const 2)) 1
    (fun g => ?_)
  rw [abs_of_nonneg (loss_range hp hn _ _).1]
  exact (loss_range hp hn _ _).2

theorem gain_int (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (e : Edge L) :
    Integrable (gain ν per β σ p e) (iid ν (Edge L)) := by
  refine int_bound (((measurable_score ν).comp (measurable_pi_apply e)).mul
    (measurable_corr _ _ _ _ _)) 1 fun g => ?_
  unfold gain
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (score_le ν _)).trans (corr_le hp hn _ _)

theorem edge_bound (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (hν : 0 ≤ mass ν)
    {t : ℝ} (ht : 0 ≤ t) {e : Edge L} (he : e.1 < e.2) (hle : t ≤ amplitude per β σ e) :
    min 1 t * mass ν * (∫ g, loss per β σ p e g ∂iid ν (Edge L)) ≤
      6 * ∫ g, gain ν per β σ p e g ∂iid ν (Edge L) := by
  have hl := loss_int (per := per) (β := β) (σ := σ) (ν := ν) hp hn e
  have hg := gain_int (per := per) (β := β) (σ := σ) (ν := ν) hp hn e
  let F := fun g => min 1 t * mass ν * loss per β σ p e g - 6 * gain ν per β σ p e g
  have hf : Integrable F (iid ν (Edge L)) :=
    (hl.const_mul _).sub (hg.const_mul 6)
  have h (g : Draw L) : (∫ u, F (Function.update g e u) ∂ν) ≤ 0 := by
    let m := fun u => corr per β σ p e (Function.update g e u)
    have hm : Measurable m := (measurable_corr _ _ _ _ _).comp (measurable_update g)
    have hb (u) : |m u| ≤ 1 := corr_le hp hn _ _
    have hgap : Integrable (gap m) ν := int_bound (by unfold gap; fun_prop) 1
      (fun u => by rw [abs_of_nonneg (gap_range hb u).1]; exact (gap_range hb u).2)
    have hs : Integrable (fun u => score ν u * m u) ν := by
      refine int_bound ((measurable_score _).mul hm) 1 fun u => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (score_le _ _)).trans (hb _)
    have hu : ∀ u, F (Function.update g e u) =
        min 1 t * mass ν * gap m u - 6 * (score ν u * m u) := by
      intro u
      simp only [F, loss, gain, Function.update_self, gap, m]
    simp only [hu]
    rw [integral_sub (hgap.const_mul _) (hs.const_mul _), integral_const_mul,
      integral_const_mul, sub_nonpos]
    refine le_trans ?_ (score_control hm hb (edge_odds hp hn per β σ g e he) (ht.trans hle))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min le_rfl hle) hν)
      (integral_nonneg fun u => (gap_range hb u).1)
  have hu := withEdge_le e hf h
  unfold F at hu
  rw [integral_sub (hl.const_mul _) (hg.const_mul _), integral_const_mul,
    integral_const_mul, sub_nonpos] at hu
  exact hu

theorem edge_concentrated (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hk : (∫ x, kernel t x ∂ν.prod ν) ≤ ε^2)
    {e : Edge L} (he : e.1 < e.2) (hle : t ≤ amplitude per β σ e) :
    (∫ g, loss per β σ p e g ∂iid ν (Edge L)) ≤ ε := by
  apply withEdge_le e (loss_int hp hn e)
  intro g
  apply le_of_sq_le_sq _ hε
  exact (gap_uniform (m := fun u => corr per β σ p e (Function.update g e u)) ht hle
    ((measurable_corr _ _ _ _ _).comp (measurable_update g)) (fun _ => corr_le hp hn _ _)
    (edge_odds hp hn per β σ g e he)).trans hk

end
end FVTerminal
