module

public import Response.SATModel.Physical
@[expose] public section

/-!
# Differentiation with genuine independent warnings

This proves the three forms of REAL-GRID (2): the site cost, each
individual moment and each logarithmic probe. No restriction to
finitely supported warning laws is used.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset
open ER (Law UnitInterval)
open SAT (Input W fullValue)
open scoped Topology

def addOne (f : Input → ℝ) (z : UnitInterval × Input) :=
  f (left z.1 z.2) + f (right z.1 z.2) - 2 * f z.2

def shifted (μ : Measure Input) (f : Input → ℝ) (s : UnitInterval) :=
  ∫ u,addOne f (s,u) ∂μ

variable {μ : Measure Input} [IsFiniteMeasure μ] {P Q M : Law} {d B t : ℝ}
  {f : Input → ℝ}

theorem Approx.center (hf : Approx f) (hb : Budget μ B) (hp : Alive P) :
    Integrable (shifted μ f) P.toMeasure ∧
    (∫ s, shifted μ f s ∂P.toMeasure) = (∫ u, f u ∂marked P μ) - 2 * ∫ u,f u ∂μ := by
  have h0 := hf.integ hb
  have h := hf.integ (hb.mark hp)
  rw [mark_formula P hf.1 h]
  rw [marked,integrable_add_measure,
      integrable_map_measure hf.1.aestronglyMeasurable left_meas.aemeasurable,
      integrable_map_measure hf.1.aestronglyMeasurable right_meas.aemeasurable] at h
  have h1 : Integrable (fun u => f (left u.1 u.2)) (P.toMeasure.prod μ) := h.1
  have h2 : Integrable (fun u => f (right u.1 u.2)) (P.toMeasure.prod μ) := h.2
  have h3 := (h0.comp_snd P.toMeasure).const_mul (2:ℝ)
  have hi : Integrable (addOne f) (P.toMeasure.prod μ) := (h1.add h2).sub h3
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ s, ∫ u,addOne f (s,u) ∂μ ∂P.toMeasure) = _
  rw [← integral_prod _ hi]
  unfold addOne
  have h12 : Integrable (fun u => f (left u.1 u.2) + f (right u.1 u.2)) (P.toMeasure.prod μ) :=
    h1.add h2
  rw [integral_sub h12 h3,integral_add h1 h2,integral_const_mul,
    integral_prod _ (h0.comp_snd P.toMeasure)]
  simp

theorem Approx.deriv (hf : Approx f) (hp : Alive P) (hq : Alive Q)
    (hd : 0 ≤ d) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (price d P Q f)
      (d * ((∫ s,shifted (path d P Q t) f s ∂Q.toMeasure) -
        ∫ s,shifted (path d P Q t) f s ∂P.toMeasure)) t := by
  have hb := path_budget hp hq hd (Set.Ioo_subset_Icc_self ht)
  rw [(hf.center hb hq).2,(hf.center hb hp).2,sub_sub_sub_cancel_right]
  exact (hf.segment hp hq hd).2 _ ht

theorem shifted_outcome (μ : Measure Input) [IsFiniteMeasure μ] (j : ℕ) (s : UnitInterval) :
    shifted μ (outcome j) s = slope μ s j := by
  have h0 (g : Input → Input) (hg : Measurable g) : Integrable (fun u => outcome j (g u)) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ))
      (((outcome_approx j).1.comp hg).aestronglyMeasurable)
    filter_upwards with u
    have hh := (SAT.report (g u).1 (g u).2).property
    exact (Real.norm_of_nonneg (pow_nonneg hh.1 j)).trans_le (pow_le_one₀ hh.1 hh.2)
  have hl := h0 (left s) (by unfold left SAT.mult; fun_prop)
  have hr := h0 (right s) (by unfold right SAT.mult; fun_prop)
  have hi : Integrable (outcome j) μ := h0 id measurable_id
  unfold shifted addOne
  have ha : Integrable (fun u => outcome j (left s u) + outcome j (right s u)) μ := hl.add hr
  dsimp only
  rw [integral_sub ha (hi.const_mul 2),integral_add hl hr,integral_const_mul]
  rfl

theorem shifted_site (hm : Alive M) (d : ℝ) {s : UnitInterval} (hs : 0 < s.val) :
    shifted (fullField d M) site s = 2 * ∫ u,obs s u ∂fullField d M := by
  have hh : ∀ᵐ u ∂fullField d M, Pos u := by
    unfold fullField SAT.independent
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (arm_pos hm.1 d),
      Measure.quasiMeasurePreserving_snd.ae (arm_pos hm.1 d)] with u ha hb
    exact ⟨ha,hb⟩
  have he : ∀ᵐ u ∂fullField d M, addOne site (s,u) = obs s u.swap + obs s u := by
    filter_upwards [hh] with u hu
    have hl : site (left s u) = site u + obs s u.swap := by
      have hm' : W (left s u).1.val (left s u).2.val = join 1 u (fullValue,s) := by
        simp only [left,SAT.mult,W,join,fullValue]
        ring
      unfold site
      rw [hm']
      exact cost_minus hs hu
    have hr : site (right s u) = site u + obs s u := site_obs hs hu
    change site (left s u) + site (right s u) - 2 * site u = _
    rw [hl,hr]
    ring
  have h1 := obs_int (μ := fullField d M) hs measurable_swap
  have h2 : Integrable (obs s) (fullField d M) := obs_int hs measurable_id
  unfold shifted
  rw [integral_congr_ae he,integral_add h1 h2,fullField,SAT.independent,integral_prod_swap (obs s)]
  ring

def test (μ : Measure Input) (s : UnitInterval) := ∫ u,obs s u ∂μ

theorem site_deriv (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (price d P Q site)
      (2*d * ((∫ s,test (path d P Q t) s ∂Q.toMeasure) -
        ∫ s,test (path d P Q t) s ∂P.toMeasure)) t := by
  have hm := hp.blend_on hq (Set.Ioo_subset_Icc_self ht)
  have he (R : Law) (hr : Alive R) : (∫ s,shifted (path d P Q t) site s ∂R.toMeasure) =
      2 * ∫ s,test (path d P Q t) s ∂R.toMeasure := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hr.1] with s hs
    exact shifted_site hm d hs
  apply (site_approx.deriv hp hq hd ht).congr_deriv
  rw [he P hp,he Q hq]
  ring

theorem moment_deriv (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (j : ℕ) :
    HasDerivAt (fun r => moment (updateLaw (arm d (blend P Q r))) j)
      (d * ((∫ s,slope (path d P Q t) s j ∂Q.toMeasure) -
        ∫ s,slope (path d P Q t) s j ∂P.toMeasure)) t := by
  have hdv := (outcome_approx j).deriv hp hq hd ht
  have h (r : ℝ) : price d P Q (outcome j) r =
      moment (updateLaw (arm d (blend P Q r))) j := read_update _ j
  simp_rw [shifted_outcome] at hdv
  simp_rw [← h]
  exact hdv

theorem probe_deriv (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) {p : UnitInterval} (hs : 0 < p.val) :
    HasDerivAt (fun r => test (path d P Q r) p)
      (d * ((∫ s,entry d (blend P Q t) s p ∂Q.toMeasure) -
        ∫ s,entry d (blend P Q t) s p ∂P.toMeasure)) t :=
  (obs_approx hs).deriv hp hq hd ht

#print axioms site_deriv
#print axioms moment_deriv
#print axioms probe_deriv
end Response.SATModel.Field
