module

public import Response.ER.Minimum
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace Response.ER

variable {k : ℕ} {d : ℝ}

theorem density_derivative (hk : 2 ≤ k) (hd : 0 < d) (P : Law) :
    HasDerivAt (fun x => phi k x P)
      (energy k P P / 2 - energy k (transform hk hd.le P) P) d := by
  let L (n : ℕ) := logVertex k (fun _ : Fin n => P)
  let g (n : ℕ) (x : ℝ) := x^(n+1) / (n+1).factorial * L (n+1)
  let dg (n : ℕ) (x : ℝ) := x^n / n.factorial * L (n+1)
  let b := d + 1
  have hb : 0 < b := by unfold b; linarith
  have ht : d ∈ Ioo 0 b := ⟨hd,lt_add_one d⟩
  have hconv (x : ℝ) (h : 0 ≤ x) :
      HasSum (fun n => g n x) (exp x * vertex k x P) := by
    have hs : HasSum (fun j => poissonMass x j * L j) (vertex k x P) :=
      (summable_vertex hk h P).hasSum
    have h0 : L 0 = 0 := by simp [L,logVertex,inputs,Z,eval,live,show k ≠ 0 by omega]
    have hs' := (hasSum_nat_add_iff' 1).mpr hs
    simp only [Finset.sum_range_one,h0,mul_zero,sub_zero] at hs'
    apply (hs'.mul_left (exp x)).congr_fun
    intro n
    unfold g poissonMass
    rw [exp_neg]
    field_simp
  let c := -log (1-1/(k:ℝ))
  have H : HasDerivAt (fun x => ∑' n, g n x) (∑' n, dg n d) d := by
    apply hasDerivAt_tsum_of_isPreconnected (g := g) (g' := dg)
      ((((mass_mean hb.le).add (mass_total hb.le)).summable.mul_right c).mul_left (exp b))
      isOpen_Ioo isPreconnected_Ioo _ _ ht (hconv d hd.le).summable ht
    · intro n x _
      convert ((hasDerivAt_pow (n+1) x).div_const ((n+1).factorial : ℝ)).mul_const (L (n+1)) using 1
      simp only [dg,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
      field_simp
    · intro n x hx
      have hL : ‖L (n+1)‖ ≤ ((n:ℝ)+1)*c := by
        have : IsProbabilityMeasure (listLaw P (n+1)) := by unfold listLaw; infer_instance
        change ‖∫ u, log (Z k (inputs u)) ∂listLaw P (n+1)‖ ≤ _
        simpa [c] using (norm_integral_le_of_norm_le_const (μ := listLaw P (n+1))
          (Eventually.of_forall fun u => log_bound hk u))
      unfold dg
      rw [norm_mul,norm_div,norm_pow,Real.norm_of_nonneg hx.1.le,Real.norm_natCast]
      apply le_trans (mul_le_mul (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hx.1.le hx.2.le n) (by positivity : (0:ℝ) ≤ n.factorial))
        hL (norm_nonneg _) (by positivity))
      simp only [poissonMass,exp_neg]
      field_simp
      exact le_rfl
  have hs : HasSum (fun j => poissonMass d j * impact hk (fun _ : Fin j => P) P)
      (energy k (transform hk hd.le P) P) := by
    rw [energy_loss hk]
    exact mean_transform hk hd.le P (loss_cont hk P)
  have ht' : HasSum (fun j => poissonMass d j * L j) (vertex k d P) :=
    (summable_vertex hk hd.le P).hasSum
  have hD : (∑' n, dg n d) = exp d * (vertex k d P - energy k (transform hk hd.le P) P) := by
    refine HasSum.tsum_eq ?_
    apply ((ht'.sub hs).mul_left (exp d)).congr_fun
    intro n
    have E : L (n+1) = L n - impact hk (fun _ : Fin n => P) P :=
      split_vertex hk (fun _ : Fin (n+1) => P) 0
    unfold dg poissonMass
    rw [E,exp_neg,← mul_sub]
    field_simp
  have Hv := (((hasDerivAt_id' d).neg.exp).mul H).add
    (((hasDerivAt_id' d).div_const 2).mul_const (energy k P P))
  rw [hD,(hconv d hd.le).tsum_eq] at Hv
  have heq : exp (-d) * -1 * (exp d * vertex k d P) +
      exp (-d) * (exp d * (vertex k d P - energy k (transform hk hd.le P) P)) +
      1 / 2 * energy k P P = energy k P P / 2 - energy k (transform hk hd.le P) P := by
    rw [exp_neg]
    field_simp
    ring
  simp only [Pi.neg_apply,heq] at Hv
  apply Hv.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hd] with x hx
  change phi k x P = exp (-x) * (∑' n, g n x) + x/2 * energy k P P
  rw [(hconv x (le_of_lt hx)).tsum_eq,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  unfold phi energy
  rw [integral_neg,mul_neg,← sub_eq_add_neg]
  rfl
end Response.ER
