module

public import SATEnergyEnvelopeDual
@[expose] public section

/-! Localized variational bound. After revealing a label block S, only
the mass of S under the output mixture matters. -/
noncomputable section
open scoped Classical Topology
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
variable {I J Q : Type} [Fintype I] [Countable J] [MeasurableSpace Q] {μ : Measure Q}
  {p : J → ℝ} {u : J → Q → ℝ} {Z : Q → ℝ} {a : I → ℝ}

theorem Envelope.restrict_mass (h : Envelope μ p u Z) {S : Set Q} :
    HasSum (fun j => p j * ∫ q in S,u j q ∂μ) (∫ q in S,Z q ∂μ) := by
  have m := ae_restrict_of_ae (μ:=μ) (s:=S) h.mix
  have n := ae_restrict_of_ae (μ:=μ) (s:=S) (ae_all_iff.mpr h.nn)
  have hh : HasSum (fun j => ∫ q in S,p j * u j q ∂μ) (∫ q in S,Z q ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun j q => p j * u j q)
      (fun j => ((h.read j).const_mul _).restrict) (fun j => ?_)
      (m.mono fun _ hx => hx.summable)
      (h.int.integrableOn.congr (m.mono fun _ hx => hx.tsum_eq.symm)) m
    filter_upwards [n] with q hq
    exact le_of_eq (Real.norm_of_nonneg (mul_nonneg (h.prob j) (hq j)))
  simpa only [integral_const_mul] using hh

theorem local_log {g Z r : ℝ} (h : 0 ≤ g) (k : 0 ≤ Z) (hr : 0 < r)
    (l : g ≠ 0 → Z ≠ 0) :
    g * log Z ≤ cash g + (log r - 1)*g + Z / r := by
  by_cases hz : g = 0
  · simpa [hz,cash] using div_nonneg k hr.le
  have hs := cash_support h (div_pos (lt_of_le_of_ne k (l hz).symm) hr)
  rw [log_div (l hz) hr.ne'] at hs
  linarith

theorem Envelope.star_le (h : Envelope μ p u Z) (j : I → J)
    (ha : ∀ i,0 ≤ a i) (hone : ∑ i,a i = 1)
    (hl : ∀ i,a i ≠ 0 → p (j i) ≠ 0)
    (hi : ∀ i, Integrable (u (j i)) μ) (ho : ∀ i, ∫ q,u (j i) q ∂μ = 1)
    (hh : Integrable (fun q => cash (emission a j u q)) μ)
    {r : ℝ} (hr : 0 < r) {S : Set Q} (hS : MeasurableSet S) (hm : (∫ q in S,Z q ∂μ) ≤ r)
    (hs : ∀ᵐ q ∂μ, emission a j u q ≠ 0 → q ∈ S) :
    (∑ i, a i * cross μ Z (u (j i))) ≤
      (∫ q,cash (emission a j u q) ∂μ) + log r := by
  have hi' : Integrable (emission a j u) μ :=
    integrable_finsetSum _ (fun i _ => (hi i).const_mul _)
  have ho' : (∫ q, emission a j u q ∂μ) = 1 := by
    unfold emission
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
    simp_rw [integral_const_mul,ho,mul_one]
    exact hone
  obtain ⟨hf,hf'⟩ := h.integral_cross j hl
  let v := S.indicator Z
  have hv : Integrable v μ := h.int.indicator hS
  have hg := hi'.const_mul (log r - 1)
  have HB : (∫ q,emission a j u q * log (Z q) ∂μ) ≤
      ∫ q,cash (emission a j u q) + (log r - 1) * emission a j u q + v q / r ∂μ := by
    apply integral_mono_ae hf ((hh.add hg).add (hv.div_const _))
    filter_upwards [hs,ae_all_iff.mpr h.nn,h.mix] with q hq hu hz
    have hpn (k) := mul_nonneg (h.prob k) (hu k)
    have hz' := (tsum_nonneg hpn).trans_eq hz.tsum_eq
    by_cases he : q ∈ S
    · change _ ≤ _ + S.indicator Z q / r
      rw [Set.indicator_of_mem he]
      apply local_log (sum_nonneg fun i _ => mul_nonneg (ha i) (hu _)) hz' hr
      intro hx he'
      apply hx
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : a i = 0
      · rw [hi,zero_mul]
      have hzi := le_antisymm ((hz.summable.le_tsum (j i) (fun k _ => hpn k)).trans_eq
        (hz.tsum_eq.trans he')) (hpn _)
      rw [(mul_eq_zero.mp hzi).resolve_left (hl i hi),mul_zero]
    · simp [v,he,not_ne_iff.mp (mt hq he),cash]
  have hsum : Integrable (fun q => cash (emission a j u q) + (log r - 1) * emission a j u q) μ := hh.add hg
  rw [hf',integral_add hsum (hv.div_const _),integral_add hh hg,
    integral_const_mul,ho',integral_div,show (∫ q,v q ∂μ) = ∫ q in S,Z q ∂μ from integral_indicator hS] at HB
  linarith only [HB,(div_le_one hr).mpr hm]

#print axioms Envelope.restrict_mass
#print axioms Envelope.star_le
end Response.SATModel.ReverseReport.Cavity
