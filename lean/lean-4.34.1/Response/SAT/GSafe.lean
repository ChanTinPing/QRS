module

public import Response.SAT.Geom
@[expose] public section
open Complex MeasureTheory
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law)
variable {r s a b t d δ ε : ℝ} {p : ℂ} {i : ℕ} {f : ℂ → ℂ}
  {P Q ρ σ : Law}

structure Safe (f : ℂ → ℂ) : Prop where
  meas : Measurable f
  at_hit : ∀ a ∈ Set.Ioc (0:ℝ) 1, ∀ p : ℂ, ‖p‖ ≤ 1 →
    AnalyticAt ℂ (fun z => f (a*(1-z))) p ∧ ‖f (a*(1-p))‖ ≤ 2

theorem pole_ok {A B : ℂ → ℂ} (ht : t ≠ 0)
    (hA : AnalyticAt ℂ A p) (hB : AnalyticAt ℂ B p)
    (h : 0 < ‖den t (A p) (B p)‖ ∧
      ‖A p*B p‖ ≤ 2*‖den t (A p) (B p)‖ ∧
      ‖A p*(1-t*B p)‖ ≤ ‖den t (A p) (B p)‖) :
    AnalyticAt ℂ (fun z => pole i t (A z) (B z)) p ∧ ‖pole i t (A p) (B p)‖ ≤ 2 := by
  simp only [pole,ht,ite_false]
  have hD : AnalyticAt ℂ (fun z => den t (A z) (B z)) p := by unfold den; fun_prop
  have hn := norm_pos_iff.mp h.1
  constructor
  · exact ((hA.mul hB).div hD hn).mul
      (((hA.mul (analyticAt_const.sub (analyticAt_const.mul hB))).div hD hn).pow i)
  rw [norm_mul,norm_pow,norm_div,norm_div]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) ((div_le_one h.1).mpr h.2.2))).trans
      ((div_le_iff₀ h.1).mpr h.2.1)

theorem safe_left (ht : t ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    Safe (fun x => pole i t x b) := by
  rcases ht.1.eq_or_lt with he|he
  · subst t
    simp only [pole,ite_true]
    refine ⟨measurable_const,fun a _ p _ => ⟨analyticAt_const,?_⟩⟩
    rw [Complex.norm_real,Real.norm_of_nonneg hb.1.le]; linarith [hb.2]
  refine ⟨by simp only [pole,he.ne',ite_false,den]; fun_prop,fun a ha p hp => ?_⟩
  exact pole_ok (A := fun z => a*(1-z)) (B := fun _ => b) he.ne'
    (by fun_prop) analyticAt_const (left ha hb ⟨he,ht.2⟩ hp)

theorem safe_right (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    Safe (pole i t a) := by
  rcases ht.1.eq_or_lt with he|he
  · subst t
    unfold pole
    simp only [ite_true]
    refine ⟨measurable_id,fun b hb p hp => ⟨by fun_prop,?_⟩⟩
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans
      ((norm_sub_le _ _).trans (by rw [norm_one]; linarith))
  refine ⟨by unfold pole; simp only [he.ne',ite_false,den]; fun_prop,fun b hb p hp => ?_⟩
  exact pole_ok (A := fun _ => a) (B := fun z => b*(1-z)) he.ne'
    analyticAt_const (by fun_prop) (right ha hb ⟨he,ht.2⟩ hp)

theorem Safe.hit (hf : Safe f) (h : Close (hits ρ) (hits σ) δ) :
    Dist ρ σ (fun x => f x.val) (2*δ) := by
  intro a ha
  have hu := hf.at_hit a.val ⟨ha,a.property.2⟩
  have hh := h.disk (f := fun z => f (a.val*(1-z))) (fun p hp => (hu p hp).1)
    (show (0:ℝ) ≤ 2 by norm_num) (fun p hp => (hu p hp.le).2)
  have hg : Measurable (fun z : ℂ => f ((a.val:ℂ)*(1-z))) := hf.meas.comp (by fun_prop :
    Measurable (fun z : ℂ => (a.val:ℂ)*(1-z)))
  rw [hits_avg _ _ hg,hits_avg _ _ hg] at hh
  simpa only [mult,sub_sub_cancel,ofReal_mul] using hh

theorem Safe.change (hf : Safe f) (hd : 0 ≤ d) (hp : Regular P) (hq : Regular Q)
    (h : Close (hits (retain P)) (hits (retain Q)) δ)
    (hs : Close (hits (armPrior d Q)) (hits ρ) ε) :
    ‖(∫ x, f x.val ∂(armPrior d P).toMeasure) - ∫ x, f x.val ∂ρ.toMeasure‖ ≤
      d*(2*δ)+2*ε := by
  have hc : Continuous (fun x : Hit => f x.val) := by
    simpa only [ofReal_one,one_mul,sub_sub_cancel] using
      slice_cont (F := fun z => f (↑(1:ℝ)*(1-z)))
        (fun z hz => (hf.at_hit 1 (by simp) z hz).1)
  have ht := dist_triangle (∫ x, f x.val ∂(armPrior d P).toMeasure)
    (∫ x, f x.val ∂(armPrior d Q).toMeasure) (∫ x, f x.val ∂ρ.toMeasure)
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add ((hf.hit h).poisson hc hp hq hd) (hf.hit hs).start)
end Response.SAT.Disk.Geo
