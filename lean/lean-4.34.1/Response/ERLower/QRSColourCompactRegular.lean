module

public import Response.ERLower.QRSColourCompactStationary
@[expose] public section

open scoped Classical BigOperators Topology
open MeasureTheory Real Finset Filter Response.ER
noncomputable section
namespace Response.ERLower.QRSColour

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [MeasurableSpace T]
    [BorelSpace T] [SecondCountableTopology T] [TopologicalSpace.PseudoMetrizableSpace T] {k : ℕ}

def compactRegularStar (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) (n : ℕ) (t : ℝ) :=
  ∫ x,compactStarRead hk P u (n+1) x ∂Measure.pi (fun _ : Fin (n+1) => (mixPhysical μ ν t).toMeasure)

theorem actual_compact_regular_push_variation (hk : 2≤k) (P : ColourFamily T k)
    (u : C(T,UnitInterval)) (μ ν : ProbabilityMeasure T) (n : ℕ)
    (hc : CompactBalance u P.P (reportDifference ν μ))
    (out : (Fin n → T) → T)
    (hp : ∀ y,scaledPrior (1/k) u (out y)=compactOldPrior hk u y)
    (hP : ∀ y a,(P.P a) (out y)=normalizedLetter (oldWord P.letter y) (some a))
    (hPush : ∀ f : C(T,ℝ),
      (∫ y,compactOldRatio hk P u y*f (out y) ∂Measure.pi (fun _ : Fin n => μ.toMeasure)) =
        ∫ x,f x ∂ν.toMeasure) :
    HasDerivWithinAt (compactRegularStar hk P u μ ν n)
      ((n+1:ℝ)*(compactEdgeMixed (compactColourKernel hk P u) ν ν -
        compactEdgeMixed (compactColourKernel hk P u) μ ν)) (Set.Icc (0:ℝ) 1) 0 := by
  have H := actual_compact_regular_marked hk P u μ ν n
  rw [actual_compact_signed_push_at_degree hk P u μ ν hc out hp hP,hPush,edgePortTest_integral] at H
  exact H

def compactRegularPotential (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) (n : ℕ) (t : ℝ) :=
  compactRegularStar hk P u μ ν n t-
    (n+1:ℝ)/2*compactEdgeMixed (compactColourKernel hk P u) (mixPhysical μ ν t) (mixPhysical μ ν t)

theorem actual_compact_regular_stationary (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) (n : ℕ)
    (hc : CompactBalance u P.P (reportDifference ν μ))
    (out : (Fin n → T) → T)
    (hp : ∀ y,scaledPrior (1/k) u (out y)=compactOldPrior hk u y)
    (hP : ∀ y a,(P.P a) (out y)=normalizedLetter (oldWord P.letter y) (some a))
    (hPush : ∀ f : C(T,ℝ),
      (∫ y,compactOldRatio hk P u y*f (out y) ∂Measure.pi (fun _ : Fin n => μ.toMeasure)) =
        ∫ x,f x ∂ν.toMeasure)
    (hsep : ∀ ⦃x y : T⦄, x≠y → ∃ i, reportCoordinate (scaledPrior (1/k) u) P.P i x≠
      reportCoordinate (scaledPrior (1/k) u) P.P i y)
    (hmax : ∀ᶠ t in 𝓝[>] (0:ℝ),
      compactRegularPotential hk P u μ ν n t≤compactRegularPotential hk P u μ ν n 0) :
    ν=μ := by
  let K := compactColourKernel hk P u
  let d : ℝ := n+1
  have hd : 0<d := by unfold d; positivity
  have H := (actual_compact_regular_push_variation hk P u μ ν n hc out hp hP hPush).sub
    ((compact_edge_path_derivative K μ ν).const_mul (d/2))
  have hs : compactEdgeMixed K μ ν=compactEdgeMixed K ν μ := by
    unfold compactEdgeMixed
    calc
      _ = ∫ z,K z.swap ∂ν.toMeasure.prod μ.toMeasure := (integral_prod_swap _).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun z => compact_colour_kernel_swap hk P u z.2 z.1))
  have he :
    d*(compactEdgeMixed K ν ν-compactEdgeMixed K μ ν) -
      d/2*(compactEdgeMixed K μ ν+compactEdgeMixed K ν μ-2*compactEdgeMixed K μ μ) =
      d*doubleReportDifference ν μ K := by
    simp only [double_report_apply,compactEdgeMixed]
    change d*(compactEdgeMixed K ν ν-compactEdgeMixed K μ ν) -
      d/2*(compactEdgeMixed K μ ν+compactEdgeMixed K ν μ-2*compactEdgeMixed K μ μ) =
      d*(compactEdgeMixed K ν ν+compactEdgeMixed K μ μ-compactEdgeMixed K ν μ-compactEdgeMixed K μ ν)
    rw [hs]
    ring
  have hD : HasDerivWithinAt (compactRegularPotential hk P u μ ν n)
      (d*doubleReportDifference ν μ K) (Set.Icc 0 1) 0 := by
    rw [← he]
    exact H.congr (fun t _ => rfl) rfl
  by_contra hdiff
  have hK : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hK2 : (2:ℝ)≤k := by exact_mod_cast hk
  have hr : (k:ℝ)*(1/k)*(1/k)<1 := by
     rw [show (k:ℝ)*(1/k)*(1/k)=1/k by field_simp]
     exact (div_lt_iff₀ hK).mpr (by linarith)
  have hPos := actual_compact_edge_strict ν μ k (1/k) hK (by positivity) hr
    u P.P P.nn P.sub hc hsep hdiff
  exact not_le_of_gt (mul_pos hd hPos) (compact_right_max_derivative hD hmax)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_compact_regular_stationary