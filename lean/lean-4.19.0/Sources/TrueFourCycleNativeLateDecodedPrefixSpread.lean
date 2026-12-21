module

public import BookJointSurvivalMixedSeries
public import TrueFourCyclePreplantedDiagnosticSpread
public import TrueFourCycleNativeLateActualMismatchChart
@[expose] public section

/-! Fixed decoded late charts are paid against the genuine
unconditional prefix. Paying the full preplant together with the
two crossing spokes and the one additional extra is one spread
application, not a product of two conditional estimates. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AnnealFixed
open JSP960.CodegreeMomentAssembly
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def decodedLateChartPrefixGate
    {I : Type*} (host : I→Graph) (good : I→Bool)
    {n b C : ℕ} (seed : Finset Edge) (seen : Finset ℕ)
    (code : CappedShapeCode n seed.card b 0 1 C) (x : I) : Bool :=
  match decodeCappedShape seed seen code with
  | none => false
  | some (_,_,X) => decide (X.card=seed.card+1+2*(b+1)) && bareSeed host good X x

theorem decoded_late_chart_gate_true_of_actual_support
    {I : Type*} (host : I→Graph) (good : I→Bool)
    {n b C : ℕ} (seed : Finset Edge) (seen : Finset ℕ)
    (code : CappedShapeCode n seed.card b 0 1 C) (x : I)
    (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge)
    (hDecode : decodeCappedShape seed seen code=some (F,marks,X))
    (hCard : X.card=seed.card+1+2*(b+1))
    (hSupport : X⊆(host x).toFinset) (hG : good x=true) :
    decodedLateChartPrefixGate host good seed seen code x=true := by
  simp [decodedLateChartPrefixGate,hDecode,hCard,bareSeed,hSupport,hG]

set_option maxHeartbeats 3900000 in
theorem actual_prefix_fixed_late_extra_chart_annealed_price
    (all : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop) (cap steps : ℕ)
    {n m₀ δ ell : ℝ} (hn : 0<n) (hm : 0<m₀-3*(steps:ℝ))
    (hδ : 0≤δ) (hEll : 0≤ell)
    (hTrack : InducedSpreadTracker all good cap steps n m₀ δ ell)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSmall : inducedSpreadLoss cap n ((m₀-3*(steps:ℝ))/m₀) δ ell≤1)
    (N b C : ℕ) (seed : Finset Edge) (seen : Finset ℕ)
    (hCap : seed.card+1+2*(b+1)≤cap)
    (mass : CappedShapeCode N seed.card b 0 1 C→PrefixTrace steps→ℝ)
    (price : ℝ) (hPrice : 0≤price) :
    let P := prefixLaw all steps g
    let ok := decodedLateChartPrefixGate (host g) (fun w=>decide (traceGood good 0 g w)) seed seen
    (∀ c w,w∈P.outcomes → ok c w=false → mass c w=0) →
    (∀ c w,w∈P.outcomes → ok c w=true → mass c w≤price) →
    (∑ c,∑ w∈P.outcomes,P.weight w*mass c w)≤
      ((N*(27^3*N)^b*(27^C*(2*(seed.card+b+2))^(2*C+3)):ℕ):ℝ) *
        ((paddedPrefixDensity cap steps n m₀ δ ell)^(seed.card+1+2*(b+1))*price) := by
  classical
  intro P ok hZero hMax
  let ρ := paddedPrefixDensity cap steps n m₀ δ ell
  have hρ : 0≤ρ := by
    have hm₀ : 0<m₀ := by linarith only [hm,Nat.cast_nonneg (α:=ℝ) steps]
    unfold ρ paddedPrefixDensity
    positivity
  have hSP (c : CappedShapeCode N seed.card b 0 1 C) :
      prob P (ok c)≤ρ^(seed.card+1+2*(b+1)) := by
    cases hDecode : decodeCappedShape seed seen c with
    | none =>
      have hEq : ok c=fun _=>false := by funext w; simp [ok,decodedLateChartPrefixGate,hDecode]
      rw [hEq]
      simp [prob,bit,pow_nonneg hρ]
    | some decoded =>
      rcases decoded with ⟨F,marks,X⟩
      by_cases hSize : X.card=seed.card+1+2*(b+1)
      · have hEq : ok c=bareSeed (host g) (fun w=>decide (traceGood good 0 g w)) X := by
          funext w
          simp [ok,decodedLateChartPrefixGate,hDecode,hSize]
        rw [hEq,←hSize]
        exact prefix_induced_spread_padded all g good cap steps hn hm hδ hEll hTrack hCanon hSmall X
          (hSize ▸ hCap)
      · have hEq : ok c=fun _=>false := by funext w; simp [ok,decodedLateChartPrefixGate,hDecode,hSize]
        rw [hEq]
        simp [prob,bit,pow_nonneg hρ]
  have hC : Fintype.card (CappedShapeCode N seed.card b 0 1 C)≤
      N*(27^3*N)^b*(27^C*(2*(seed.card+b+2))^(2*C+3)) := by
    simpa using capped_entropy_polynomial_le N seed.card b 0 1 C 1 (by decide) (by decide)
  calc
    _ ≤ ∑ c,prob P (ok c)*price := by
      apply Finset.sum_le_sum
      intro c _
      unfold prob
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro w hw
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg w hw)
      cases he : ok c w with
      | false => simp [he,bit,hZero c w hw he]
      | true => simpa [he,bit] using hMax c w hw he
    _ ≤ ∑ _ : CappedShapeCode N seed.card b 0 1 C,ρ^(seed.card+1+2*(b+1))*price :=
      Finset.sum_le_sum (fun c _=>mul_le_mul_of_nonneg_right (hSP c) hPrice)
    _ = (Fintype.card (CappedShapeCode N seed.card b 0 1 C):ℝ)*(ρ^(seed.card+1+2*(b+1))*price) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)

end
end JSP960.TrueFourCycle
