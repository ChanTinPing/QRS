module

public import Response.SAT.Pass
@[expose] public section
open MeasureTheory Complex
noncomputable section
namespace Response.SAT.Disk
open ER (Law)
variable {ι : Type} [Fintype ι] {c u v : ι → ℝ} {a b d δ ε : ℝ} {P Q ρ σ : Law}

def test (c u v : ι → ℝ) (p : Input) := action c u v p.1 p.2
def value (c u v : ι → ℝ) (ρ σ : Law) :=
  ∫ p, test c u v p ∂independent ρ σ

theorem test_int (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (hρ : Live ρ) (hσ : Live σ) : Integrable (test c u v) (independent ρ σ) := by
  have hm : Measurable (test c u v) :=
    response_meas (A := fun x : Input => (x.1.val:ℂ)) (B := fun x : Input => (x.2.val:ℂ))
      (by fun_prop) (by fun_prop)
  apply (integrable_const (μ := independent ρ σ) (8*stdNorm c u v)).mono' hm.aestronglyMeasurable
  have hp : ∀ᵐ p ∂independent ρ σ, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hρ
  have hq : ∀ᵐ p ∂independent ρ σ, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hσ
  filter_upwards [hp,hq] with p ha hb
  simpa only [test,action,sub_zero,mul_one] using left_disk hc hu hv
    ⟨ha,p.1.property.2⟩ ⟨hb,p.2.property.2⟩ (by simp : ‖(0:ℂ)‖ < 1)

theorem alter (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (hρ : Live ρ) (hσ : Live σ)
    (h₁ : ∀ b : Hit, 0 < b.val →
        ‖(∫ x, action c u v x b ∂ρ.toMeasure) - ∫ x, action c u v x b ∂σ.toMeasure‖ ≤ a)
    (h₂ : ∀ x : Hit, 0 < x.val →
        ‖(∫ y, action c u v x y ∂ρ.toMeasure) - ∫ y, action c u v x y ∂σ.toMeasure‖ ≤ b) :
    ‖value c u v ρ ρ - value c u v σ σ‖ ≤ a+b := by
  have h := dist_triangle (value c u v ρ ρ) (value c u v σ ρ) (value c u v σ σ)
  simp only [dist_eq_norm] at h
  have hrr := test_int hc hu hv hρ hρ
  have hsr := test_int hc hu hv hσ hρ
  have hss := test_int hc hu hv hσ hσ
  apply h.trans
  unfold value independent at *
  apply add_le_add
  · rw [integral_prod_symm _ hrr,integral_prod_symm _ hsr,
      ← integral_sub hrr.integral_prod_right hsr.integral_prod_right]
    simpa only [test,probReal_univ,mul_one] using!
      norm_integral_le_of_norm_le_const (hρ.mono h₁)
  rw [integral_prod _ hsr,integral_prod _ hss,
    ← integral_sub hsr.integral_prod_left hss.integral_prod_left]
  simpa only [test,probReal_univ,mul_one] using!
    norm_integral_le_of_norm_le_const (hσ.mono h₂)

theorem replacement (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (hd : 0 ≤ d) (hp : Regular P) (hq : Regular Q) (hρ : Live ρ)
    (h : Close (hits (retain P)) (hits (retain Q)) δ)
    (hs : Close (hits (armPrior d Q)) (hits ρ) ε) :
    ‖value c u v (armPrior d P) (armPrior d P) - value c u v ρ ρ‖ ≤
      (8+(4+64/9))*(d*δ+ε) * stdNorm c u v := by
  have hl : Live (armPrior d P) := (hp.safe_arm d).1
  have hr : Live (armPrior d Q) := (hq.safe_arm d).1
  have h₁ := alter hc hu hv hl hr
    (fun b hb => (hit_left hc hu hv hb h).poisson (left_cont c hu hv hb) hp hq hd)
    (fun x hx => (hit_right hc hu hv hx h).poisson (right_cont c hu hv hx) hp hq hd)
  have h₂ := alter hc hu hv hr hρ
    (fun b hb => (hit_left hc hu hv hb hs).start)
    (fun x hx => (hit_right hc hu hv hx hs).start)
  have ht := dist_triangle (value c u v (armPrior d P) (armPrior d P))
    (value c u v (armPrior d Q) (armPrior d Q)) (value c u v ρ ρ)
  simp only [dist_eq_norm] at ht
  apply (ht.trans (add_le_add h₁ h₂)).trans
  exact le_of_eq (by ring)
end Response.SAT.Disk
#print axioms Response.SAT.Disk.replacement
