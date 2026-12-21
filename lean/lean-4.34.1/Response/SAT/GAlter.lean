module

public import Response.SAT.GSafe
@[expose] public section
open Complex MeasureTheory
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law)
variable {a b t d δ ε : ℝ} {i : ℕ} {P Q ρ σ : Law}

def test (i : ℕ) (t : ℝ) (p : Input) := pole i t p.1.val p.2.val

def value (i : ℕ) (t : ℝ) (ρ σ : Law) :=
  ∫ p, test i t p ∂independent ρ σ

theorem test_int (ht : t ∈ Set.Icc (0:ℝ) 1) (hρ : Live ρ) (hσ : Live σ) :
    Integrable (test i t) (independent ρ σ) := by
  have hm : Measurable (test i t) := by
    unfold test pole den
    split <;> fun_prop
  apply (integrable_const (μ := independent ρ σ) (2:ℝ)).mono' hm.aestronglyMeasurable
  have hp : ∀ᵐ p ∂independent ρ σ, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hρ
  have hq : ∀ᵐ p ∂independent ρ σ, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hσ
  filter_upwards [hp,hq] with p ha hb
  simpa only [test,sub_zero,mul_one] using
    ((safe_left (i := i) ht ⟨hb,p.2.property.2⟩).at_hit p.1.val ⟨ha,p.1.property.2⟩
      0 (by simp)).2

theorem replacement (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hp : Regular P) (hq : Regular Q) (hρ : Live ρ)
    (h : Close (hits (retain P)) (hits (retain Q)) δ)
    (hs : Close (hits (armPrior d Q)) (hits ρ) ε) :
    ‖value i t (armPrior d P) (armPrior d P) - value i t ρ ρ‖ ≤ 4*(d*δ+ε) := by
  have hl : Live (armPrior d P) := (hp.safe_arm d).1
  have h₁ := dist_triangle (value i t (armPrior d P) (armPrior d P))
    (value i t ρ (armPrior d P)) (value i t ρ ρ)
  simp only [dist_eq_norm] at h₁
  have hrr := test_int (i := i) ht hl hl
  have hsr := test_int (i := i) ht hρ hl
  have hss := test_int (i := i) ht hρ hρ
  apply h₁.trans
  rw [show 4*(d*δ+ε) = (d*(2*δ)+2*ε)+(d*(2*δ)+2*ε) by ring]
  unfold value independent at *
  apply add_le_add
  · rw [integral_prod_symm _ hrr,integral_prod_symm _ hsr,
      ← integral_sub hrr.integral_prod_right hsr.integral_prod_right]
    simpa only [test,probReal_univ,mul_one] using!
      norm_integral_le_of_norm_le_const (hl.mono fun y hy =>
        (safe_left (i := i) ht ⟨hy,y.property.2⟩).change hd hp hq h hs)
  rw [integral_prod _ hsr,integral_prod _ hss,
    ← integral_sub hsr.integral_prod_left hss.integral_prod_left]
  simpa only [test,probReal_univ,mul_one] using!
    norm_integral_le_of_norm_le_const (hρ.mono fun x hx =>
      (safe_right (i := i) ht ⟨hx,x.property.2⟩).change hd hp hq h hs)

def row (i : ℕ) (t : ℝ) (A B : ℝ) :=
  A*B/(A+(1-A)*t*B) * (A*(1-t*B)/(A+(1-A)*t*B))^i

def mean (i : ℕ) (t : ℝ) (ρ : Law) :=
  ∫ p, row i t p.1.val p.2.val ∂independent ρ ρ

theorem real_value (hρ : Live ρ) :
    (value i t ρ ρ).re = mean i t ρ := by
  have he : value i t ρ ρ = ∫ p, (↑(row i t p.1.val p.2.val):ℂ) ∂independent ρ ρ := by
    apply integral_congr_ae
    have hp : ∀ᵐ p ∂independent ρ ρ, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hρ
    filter_upwards [hp] with p ha
    unfold test pole den row
    split
    · subst t
      simp [mul_div_cancel_left₀ _ ha.ne',ha.ne']
    push_cast
    rfl
  rw [he,integral_complex_ofReal,ofReal_re]
  rfl

theorem compare (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hd' : d ≤ 6.40018) (hp : Regular P) (hq : Regular Q) (hρ : Live ρ)
    (h : Close (hits (retain P)) (hits (retain Q)) 0.00000099)
    (hs : Close (hits (armPrior d Q)) (hits ρ) 0.000000083) :
    mean i t (armPrior d P) ≤ mean i t ρ + 0.000026 := by
  rw [← real_value hρ,← real_value (show Live (armPrior d P) from (hp.safe_arm d).1)]
  have he := (re_le_norm _).trans (replacement (i := i) ht hd hp hq hρ h hs)
  rw [sub_re] at he
  linarith
end Response.SAT.Disk.Geo
#print axioms Response.SAT.Disk.Geo.compare
