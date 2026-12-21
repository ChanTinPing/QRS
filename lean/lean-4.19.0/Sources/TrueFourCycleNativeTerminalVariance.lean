module

public import TrueFourCycleNativeTerminalEndpoint
@[expose] public section

/-! Efron--Stein for the genuine C4 score under the actual fresh
suffix, then anneal over kept prefixes. The score is centered at the
conditional suffix mean, not the unconditional terminal coefficient. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeTerminalC4Variance (n : ℕ) (T : Finset Offer) (g : Graph) (p : ℝ) : ℝ :=
  let os := suffixCatalog T g
  let lab := c4SuffixLabel T g
  let d := Fintype.card (OfferType os)
  let f := c4PhaseScore n d g (fun j => (lab j).val) p
  ∫ x,(f x-rootMean clockMeasure f)^2 ∂(PriorityClockLaw.clockMeasure clockMeasure)

structure NativeTerminalC4Geometry (n : ℕ) (g : Graph) : Prop where
  degree : ∀ i,observedDegree (terminalEdgeMask (c4PhaseHost n g)) i ≤ (n:ℝ)^(101/200:ℝ)
  codegree : ∀ a b,a≠b →
    (∑ c,edgeWeight (terminalEdgeMask (c4PhaseHost n g)) a c*
      edgeWeight (terminalEdgeMask (c4PhaseHost n g)) c b)≤(n:ℝ)^(1/200:ℝ)

theorem eventually_native_terminal_C4_lipschitz_scalar :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0≤p → p≤(n:ℝ)^(-99/200:ℝ) →
      let N := (n:ℝ)
      let Δ := N^(101/200:ℝ)
      let Q := N^(1/200:ℝ)
      (Δ+N*p)*(Q+2*Δ*p+N*p^2+4)≤N^(53/100:ℝ) := by
  have hAbs := eventual_const_rpow_absorption (c:=16) (a:=(103/200:ℝ))
    (b:=(53/100:ℝ)) (by norm_num)
  filter_upwards [hAbs,eventually_ge_atTop (1:ℕ)] with n hA hn
  intro p hp hp' N Δ Q
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hD : Δ=N^(101/200:ℝ) := rfl
  have hP : N*p≤Δ := by
    apply (mul_le_mul_of_nonneg_left hp' hN0.le).trans_eq
    rw [←Real.rpow_one N,← Real.rpow_add hN0]
    congr 1
    norm_num
  have hD0 : 0≤Δ := by unfold Δ; positivity
  have hC : Δ*p≤N^(1/100:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hp' hD0).trans_eq
    rw [hD,←Real.rpow_add hN0]
    congr 1
    norm_num
  have hPC : N*p^2≤N^(1/100:ℝ) :=
    (show N*p^2≤Δ*p by nlinarith only [mul_le_mul_of_nonneg_right hP hp]).trans hC
  have hQ : Q≤N^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hR : 1≤N^(1/100:ℝ) := Real.one_le_rpow hN (by norm_num)
  have hProd := mul_le_mul (show Δ+N*p≤2*Δ by linarith)
    (show Q+2*Δ*p+N*p^2+4≤8*N^(1/100:ℝ) by linarith)
    (show 0≤Q+2*Δ*p+N*p^2+4 by unfold Q; positivity) (by positivity)
  apply hProd.trans
  calc
    _ = 16*N^(103/200:ℝ) := by
      change (2*N^(101/200:ℝ))*(8*N^(1/100:ℝ))=_
      rw [mul_mul_mul_comm,←Real.rpow_add hN0]
      congr 1 <;> norm_num
    _ ≤ _ := hA

theorem eventually_native_terminal_C4_variance_at_endpoint :
    ∀ᶠ n : ℕ in atTop, ∀ (T : Finset Offer) (g : Graph) (p : ℝ),
      NativeTerminalC4Geometry n g → 0≤p → p≤(n:ℝ)^(-99/200:ℝ) →
      nativeTerminalC4Variance n T g p≤(n:ℝ)^(53/50:ℝ)/2*nativeTerminalRepivotSum n T g := by
  filter_upwards [eventually_native_terminal_C4_lipschitz_scalar,eventually_ge_atTop (1:ℕ)]
    with n hn hN
  intro T g p hG hp hp'
  let Δ := (n:ℝ)^(101/200:ℝ)
  let Q := (n:ℝ)^(1/200:ℝ)
  let os := suffixCatalog T g
  let lab := c4SuffixLabel T g
  let d := Fintype.card (OfferType os)
  let μ : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure clockMeasure
  let cost (i : Fin d) := ∫ x,(c4PhaseRepivot n d g (fun j => (lab j).val) i x)^2 ∂μ
  have hN' : (1:ℝ)≤n := by exact_mod_cast hN
  have hN0 : (0:ℝ)<n := by linarith
  have hP1 : p≤1 := hp'.trans ((Real.rpow_le_rpow_of_exponent_le hN' (show (-99/200:ℝ)≤0 by norm_num)).trans_eq
      (Real.rpow_zero _))
  have hD0 : 0≤Δ := by unfold Δ; positivity
  have hQ0 : 0≤Q := by unfold Q; positivity
  have hB : 0≤nativeTerminalRepivotSum n T g := Finset.sum_nonneg fun i _ =>
    integral_nonneg (fun _ => sq_nonneg _)
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have h := actual_suffix_c4_variance_from_cascade n d g (fun j => (lab j).val) clockMeasure hp hP1 hD0 hQ0
    hG.degree hG.codegree cost (fun _ => le_rfl)
  change nativeTerminalC4Variance n T g p≤
    ((Δ+(n:ℝ)*p)*(Q+2*Δ*p+(n:ℝ)*p^2+4))^2/2*nativeTerminalRepivotSum n T g at h
  apply h.trans
  have hR : 0≤(Δ+(n:ℝ)*p)*(Q+2*Δ*p+(n:ℝ)*p^2+4) := by positivity
  have hC := pow_le_pow_left₀ hR (hn p hp hp') 2
  rw [←Real.rpow_mul_natCast hN0.le,show (53/100:ℝ)*(2:ℕ)=53/50 by norm_num] at hC
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC (by norm_num)) hB

end
end JSP960.TrueFourCycle

