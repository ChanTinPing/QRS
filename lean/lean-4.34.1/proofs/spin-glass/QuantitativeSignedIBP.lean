module

public import SignedCorrelation
@[expose] public section

/-! # Replica and residual identities of the finite signed model

The fields are the two coordinates of `z`. A label pair `s` represents the
two vectors `m.A s.1` and `m.A s.2`. The finite normalized prior in
`SignedProof.Model` may have zero masses and repeated vector images.
Here `m.v` is the field strength and `m.P a z` is the tilted joint law.
-/

namespace QuantitativeSigned
open GaussianPairLaw SignedProof MeasureTheory Real
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I] (m : Model U I)

/-- The exchanged overlap difference is the dot product of the differences. -/
theorem delta_dot (s t : U × U) :
    Covariance.delta m.q s t =
      ∑ i, (m.A s.1 i - m.A t.1 i) * (m.A s.2 i - m.A t.2 i) := by
  simp only [Covariance.delta, Covariance.overlap, m.q_dot, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- (5). Each replica pair has law `m.P a z` at these same fixed fields. -/
theorem signs {a : ℝ} (ha : 0 ≤ a) (z : Pair I) :
    Covariance.rep (m.P a z) (Covariance.delta m.q) ≤ 0 ∧
    Covariance.rep (m.P a z) (fun s t =>
      (2 - m.q s.1 s.2 - m.q t.1 t.2) * Covariance.delta m.q s t) ≤ 0 := by
  refine ⟨m.plain_sign ha z, ?_⟩
  simp only [sub_sub]
  exact m.wt_sign ha z

omit [Fintype U] in
private theorem one_bound : ∀ _ : U × U, |(1:ℝ)| ≤ 2 := by intro; norm_num

theorem plain_eq (a : ℝ) : m.plain a = fun z => (2 / m.v) * m.K a (fun _ => 1) z := by
  funext z
  have hv := m.hv
  have h := m.K_plain a z
  field_simp
  nlinarith only [mul_left_cancel₀ hv.ne' (show m.v * (m.v * m.plain a z) =
    m.v * (2 * m.K a (fun _ => 1) z) by nlinarith only [h])]

theorem plain_int (a r : ℝ) : Integrable (m.plain a) (law r) := by
  rw [plain_eq]
  exact (m.K_int a r (h := fun _ => 1) one_bound).const_mul _

theorem plain_integral (a r : ℝ) :
    (∫ z, m.plain a z ∂law r) = 2 * (∫ z, m.K a (fun _ => 1) z ∂law r) / m.v := by
  rw [plain_eq, integral_const_mul]
  ring

/-- (6). The two derivatives and the sign, with the replica integral written out. -/
theorem differentiate {a r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (m.F a) (m.v ^ 2 * (∫ z, m.plain a z ∂law r) / 2) r ∧
    deriv (m.F a) r ≤ 0 ∧
    HasDerivAt (deriv (fun t => m.F t r))
      (∫ z, Covariance.mean (m.P a z) (fun s => m.q s.1 s.2 ^ 2) -
        (Covariance.mean (m.P a z) (fun s => m.q s.1 s.2)) ^ 2 ∂law r) a := by
  classical
  have h : HasDerivAt (m.F a) (m.v ^ 2 * (∫ z, m.plain a z ∂law r) / 2) r := by
    rw [plain_integral]
    exact m.correlation a hr
  refine ⟨h, ?_, ?_⟩
  · rw [h.deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (integral_nonpos (m.plain_sign ha))) (by norm_num)
  · simp only [sq]
    exact second_diff m.w m.w_meas m.w_nonneg m.w_total m.q m.q_bound a r

/-- Residual at the actual two labels, before any thermal average. -/
def Z (r : ℝ) (z : Pair I) (s : U × U) :=
  -m.T r z s.2 - m.T r z.swap s.1

theorem Z_eq (r : ℝ) (z : Pair I) (s : U × U) :
    Z m r z s = -(∑ i, (z.1 i - r * z.2 i) * m.A s.2 i) -
      ∑ i, (z.2 i - r * z.1 i) * m.A s.1 i := rfl

def zMean (a r : ℝ) (z : Pair I) := Covariance.mean (m.P a z) (Z m r z)

def phiZ (a r : ℝ) (z : Pair I) :=
  Covariance.mean (m.P a z) (fun s => m.phi s * Z m r z s)

def negZ (a r : ℝ) (z : Pair I) :=
  Covariance.mean (m.P a z) (fun s => max (-(Z m r z s)) 0)

variable {m} {r : ℝ}

theorem swapped (hr : r ∈ Set.Icc (0 : ℝ) 1) {f : Pair I → ℝ} (hf : Integrable f (law r)) :
    Integrable (fun z => f z.swap) (law r) ∧
    (∫ z, f z.swap ∂law r) = ∫ z, f z ∂law r := by
  have hs : MeasurePreserving (Prod.swap : Pair I → Pair I) (law r) (law r) :=
    ⟨measurable_swap, swap_law hr⟩
  refine ⟨hs.integrable_comp_of_integrable hf, ?_⟩
  have hx := integral_map hs.measurable.aemeasurable (f := f)
    (by rw [hs.map_eq]; exact hf.aestronglyMeasurable)
  rw [hs.map_eq] at hx
  exact hx.symm

variable (m)

theorem symmetric_J (a r : ℝ) {h : U × U → ℝ} (hs : ∀ s, h s.swap = h s) (z : Pair I) :
    Covariance.mean (m.P a z) (fun s => h s * Z m r z s) =
      -(m.J a r h z + m.J a r h z.swap) := by
  rw [m.J_eq, m.J_eq, m.mean_swap]
  simp only [Covariance.mean, hs, Prod.snd_swap, Z, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem both_J (a : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) {h : U × U → ℝ}
    (hs : ∀ s, h s.swap = h s) (hh : ∀ s, |h s| ≤ 2) :
    let f := fun z => Covariance.mean (m.P a z) (fun s => h s * Z m r z s)
    Integrable f (law r) ∧ (∫ z, f z ∂law r) =
      -2 * (1 - r ^ 2) * ∫ z, m.K a h z ∂law r := by
  classical
  have hi := m.J_int a hr hh
  obtain ⟨hj, he⟩ := swapped hr hi
  dsimp only
  simp_rw [symmetric_J m a r hs]
  refine ⟨(hi.add hj).neg, ?_⟩
  rw [integral_neg, integral_add hi hj, he, m.J_ibp a hr hh]
  ring

/-- (9). No restriction on the tilt is needed for integration by parts. -/
theorem ibp (a : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (zMean m a r) (law r) ∧
    (∫ z, zMean m a r z ∂law r) = -m.v * (1 - r ^ 2) * ∫ z, m.plain a z ∂law r := by
  have h := both_J m a hr (h := fun _ => 1) (fun _ => rfl) one_bound
  simp only [one_mul] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [plain_integral]
  have hv := m.hv
  field_simp

/-- The first line of (10) uses this two-replica observable. -/
def score (a : ℝ) (z : Pair I) :=
  Covariance.rep (m.P a z) (fun s t =>
    m.phi s * (2 * m.q s.1 s.2 - m.q t.1 s.2 - m.q s.1 t.2))

theorem score_eq (a : ℝ) (z : Pair I) :
    -(score m a z) = curvature m.w m.q a z - m.wt a z / 2 :=
  Covariance.weighted_score (m.sum_one a z) m.q

theorem score_K (a : ℝ) (z : Pair I) :
    score m a z = (m.K a m.phi z + m.K a m.phi z.swap) / m.v := by
  have h := m.K_weighted a z
  rw [← score_eq m] at h
  exact (eq_div_iff m.hv.ne').mpr (by linarith)

theorem score_integral (a : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (score m a) (law r) ∧
    (∫ z, score m a z ∂law r) = 2 * (∫ z, m.K a m.phi z ∂law r) / m.v := by
  have hi := m.K_int a r m.phi_abs
  obtain ⟨hj, he⟩ := swapped hr hi
  rw [show score m a = _ from funext (score_K m a)]
  refine ⟨(hi.add hj).div_const _, ?_⟩
  rw [integral_div, integral_add hi hj, he, two_mul]

theorem weighted_integral (a : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (m.wt a) (law r) ∧
    -(∫ z, score m a z ∂law r) = Interpolation.second m.F a r - (∫ z, m.wt a z ∂law r) / 2 := by
  have he : m.wt a = fun z => 2 * (curvature m.w m.q a z + score m a z) := by
    funext z
    linarith only [score_eq m a z]
  have hi := m.curvature_int a r
  have hj := (score_integral m a hr).1
  rw [he]
  refine ⟨(hi.add hj).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hi hj, m.second_eq]
  ring

/-- (10). Both equalities, including the unsymmetrized two-replica term. -/
theorem weighted (a : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (phiZ m a r) (law r) ∧
    (∫ z, phiZ m a r z ∂law r) / (m.v * (1 - r ^ 2)) = -(∫ z, score m a z ∂law r) ∧
    -(∫ z, score m a z ∂law r) =
      Interpolation.second m.F a r - (∫ z, m.wt a z ∂law r) / 2 := by
  have hq (s : U × U) : m.phi s.swap = m.phi s := by
    simp only [Model.phi, Prod.fst_swap, Prod.snd_swap, m.q_symm s.2 s.1]
  have hr' := Set.Ico_subset_Icc_self hr
  obtain ⟨hi, he⟩ := both_J m a hr' hq m.phi_abs
  refine ⟨hi, ?_, (weighted_integral m a hr').2⟩
  unfold phiZ
  rw [he, (score_integral m a hr').2]
  have hv := m.hv
  have hn : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  field_simp

end
end QuantitativeSigned
