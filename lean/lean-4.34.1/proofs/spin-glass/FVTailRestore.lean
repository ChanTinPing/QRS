module

public import FVTailBand
public import FVCompareShrink
@[expose] public section

/-!
# Restoring the finite window on the common disorder

The deleted log weight is the limsup of the finite cuts. This choice
makes the weight measurable everywhere. Only finitely many terms were
deleted, so the original convergence gives the exact identity almost
surely, without conditioning a null event in the coupling space.
-/

namespace FVTail
open MeasureTheory Filter Real Covariance FVExterior SpinChain FVGibbs
open BoundaryGap (Selection left block)
open InfiniteExterior (Ω naturalCut)
open scoped Topology
noncomputable section

variable {S : Type} [Fintype S] [Nonempty S] {L M n r : ℕ} {i z : ℤ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}

def prob (H : S → ℝ) (x : S) := exp (H x) / ∑ y, exp (H y)

omit [Nonempty S] in
theorem prob_nonneg (H : S → ℝ) (x : S) : 0 ≤ prob H x :=
  div_nonneg (exp_pos _).le (Finset.sum_nonneg fun _ _ => (exp_pos _).le)

theorem prob_total (H : S → ℝ) : ∑ x, prob H x = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne'

theorem prob_add (H T : S → ℝ) :
    prob (fun x => H x + T x) = law (prob H) T 1 := by
  have h (x : S) : ray (prob H) T 1 x = exp (H x + T x) / ∑ y, exp (H y) := by
    rw [ray,prob,one_mul,exp_add,div_mul_eq_mul_div]
  have hn : ∑ y, exp (H y) ≠ 0 := (Finset.sum_pos (fun _ _ => exp_pos _)
    Finset.univ_nonempty).ne'
  funext x
  rw [law, Covariance.norm, h]
  simp_rw [h]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hn]
  rfl

def base (z : ℤ) (β σ : ℝ) (ω : Ω) : Spin L → ℝ := prob (frozen z β σ ω)

theorem base_measurable (z : ℤ) (β σ : ℝ) (x : Spin L) :
    Measurable (fun ω => base z β σ ω x) := by
  have h (y : Spin L) : Measurable (fun ω => frozen z β σ ω y) :=
    Measurable.limsup fun _ => by unfold cut; fun_prop
  unfold base prob
  exact (h x).exp.div (Finset.measurable_fun_sum _ fun y _ => (h y).exp)

theorem mass_eq (β σ : ℝ) (ω : Ω) (hi : i ∈ block j n)
    (h : ∀ l : Fin (BoundaryGap.size n), Tendsto (fun k => naturalCut (left j n) σ l k ω)
      atTop (𝓝 ((project _ (left j n) σ ω).2 l))) (r M : ℕ) :
    mass β σ j n ω = restored (base (left j n) β σ (erase (key (M := M) i r) ω))
      (coefficient β σ r) (signs (left j n) i r) (chosen (key (M := M) i r) ω) := by
  let z := left j n
  let L := BoundaryGap.size n
  have he (x : Spin L) :
      ray (fun y => exp (β * ChainBoundary.charge 1 (project L z σ ω).2 y))
        (energy false σ (project L z σ ω).1) β x = exp (full z β σ ω x) := by
    rw [ray,← exp_add,full,add_comm]
  have hm : mass β σ j n ω = prob (full (L := L) z β σ ω) := by
    funext x
    let v := ray (fun y => exp (β * ChainBoundary.charge 1 (project L z σ ω).2 y))
      (energy false σ (project L z σ ω).1) β
    change v x / ∑ y, v y = exp (full z β σ ω x) / ∑ y : Spin L, exp (full z β σ ω y)
    exact congrArg₂ (· / ·) (he x) (Finset.sum_congr rfl fun y _ => he y)
  rw [hm,restored,base,← prob_add]
  exact congrArg prob (funext fun x => erase_eq β σ ω hi h r M x)

def finiteRisk (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) (i : ℤ)
    (r M : ℕ) (ε : ℝ) :=
  mean (mass β σ j n ω) (flag (fun e : Band M => e.1.val) (coefficient β σ r)
    (signs (left j n) i r) ε (chosen (key i r) ω))

theorem finiteRisk_meas (β σ : ℝ) (j : Selection) (n : ℕ) (i : ℤ)
    (r M : ℕ) (ε : ℝ) :
    Measurable (fun ω => finiteRisk β σ j n ω i r M ε) :=
  Finset.measurable_fun_sum _ fun x _ => (measurable_mass β σ j n x).mul
    ((measurable_flag _ _ _ _ x).comp (measurable_chosen _))

theorem finiteRisk_bound (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) (i : ℤ)
    (r M : ℕ) (ε : ℝ) : ‖finiteRisk β σ j n ω i r M ε‖ ≤ 1 := by
  let f := flag (fun e : Band M => e.1.val) (coefficient β σ r)
    (signs (L := BoundaryGap.size n) (left j n) i r) ε (chosen (key i r) ω)
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := flag_range _ _ _ _ _ x
  have hp := mass_nonneg β σ j n ω
  have h : 0 ≤ mean (mass β σ j n ω) f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hf x).1
  change ‖mean (mass β σ j n ω) f‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  exact (Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hp x) (hf x).2).trans_eq
    (mass_total _ _ _ _ _)

private theorem expose {I : Type} [Fintype I] {k : I → Key} (hk : Function.Injective k)
    {S : Type} [Fintype S] (p : Ω → S → ℝ)
    (hp : ∀ ω s, 0 ≤ p ω s) (ht : ∀ ω, ∑ s, p ω s = 1)
    (hme : ∀ s, Measurable (fun ω => p ω s))
    {b : I → S → ℝ} (hb : ∀ i s, |b i s| = 1)
    (t : I → ℕ) (d : I → ℝ) {ε W : ℝ} (he : 0 < ε) (hW : 0 < W)
    (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : Integrable (fun x => x^2) ν)
    (hV : variances ν d ≤ W) :
    (∫ ω, chance (p (erase k ω)) t d b ε (chosen k ω) ∂μ ν) ≤ W / ε^2 + √(W/2) := by
  let P := (μ ν).map (erase k)
  let : IsProbabilityMeasure P := erase_prob ν k
  let F (w : Ω × (I → ℝ)) := chance (p w.1) t d b ε w.2
  have hF : Integrable F (P.prod (FVTerminal.iid ν I)) :=
    chance_int (Ω := Ω × (I → ℝ)) (ρ := P.prod (FVTerminal.iid ν I))
      (g := Prod.snd) (p := fun w => p w.1) (fun x => (hme x).comp measurable_fst)
      measurable_snd (fun w => hp w.1) (fun w => ht w.1) t d b ε
  have hF' : Integrable F ((μ ν).map (fun ω => (erase k ω, chosen k ω))) := by
    rw [split_law ν hk]
    exact hF
  have h₁ := integral_map ((measurable_erase k).prodMk (measurable_chosen k)).aemeasurable
    hF'.aestronglyMeasurable
  rw [split_law ν hk] at h₁
  refine h₁.symm.le.trans ?_
  rw [integral_prod F hF]
  have h₂ (ω : Ω) : (∫ g, F (ω,g) ∂FVTerminal.iid ν I) ≤ W/ε^2 + √(W/2) :=
    risk_finite hi hm hv (hp ω) (ht ω) hb t d he hW hV
  have h₃ := integral_mono hF.integral_prod_left (integrable_const (W/ε^2 + √(W/2))) h₂
  simpa only [integral_const,probReal_univ,one_smul] using h₃

theorem restored_risk (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hsite : i ∈ block j n)
    {ε W : ℝ} (he : 0 < ε) (hW : 0 < W)
    (hV : variances ν (coefficient (M := M) β σ r) ≤ W) :
    (∫ ω, finiteRisk β σ j n ω i r M ε ∂μ ν) ≤ W / ε^2 + √(W/2) := by
  let L := BoundaryGap.size n
  let z := left j n
  let k := key (M := M) i r
  let t (e : Band M) := e.1.val
  let d := coefficient (M := M) β σ r
  let b := signs (L := L) (M := M) z i r
  let p := base (L := L) z β σ
  have hx := expose (key_inj (M := M) i r) p
    (fun ω => prob_nonneg _) (fun ω => prob_total _)
    (base_measurable z β σ) (b := b) (signs_abs z i r)
    t d he hW hi hm (FVCompare.finite_second hv) hV
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hx
  filter_upwards [all_exteriors_ae hs hm hv] with ω hω
  exact congrArg (fun q => mean q (flag t d b ε (chosen k ω)))
    (mass_eq β σ ω hsite (hω L z) r M)

end
end FVTail
