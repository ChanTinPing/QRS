module

public import Response.ERLower.QRSColourCompactCavity
@[expose] public section

open scoped Classical BigOperators
open MeasureTheory Real Finset Response.ER Response.ER.Channel
noncomputable section
namespace Response.ERLower.QRSColour

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [MeasurableSpace T]
    [BorelSpace T] [SecondCountableTopology T] {k : ℕ}

def compactColourKernel (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval)) : C(T×T,ℝ) :=
  actualCompactKernel (compactDot P.P) (geometricArg k (scaledPrior (1/k) u))
    (fun z => ((scaled_geometric_mem k (1/k) (by positivity) (by positivity) u z).2).trans_lt (by
      have h : (2:ℝ)≤k := by exact_mod_cast hk
      have hK : (0:ℝ)<k := by linarith
      rw [show (k:ℝ)*(1/k)*(1/k)=1/k by field_simp]
      exact (div_lt_iff₀ hK).mpr (by linarith)))

def compactEdgeMixed (K : C(T×T,ℝ)) (a b : ProbabilityMeasure T) :=
  ∫ z,K z ∂a.toMeasure.prod b.toMeasure

def freshSection (K : C(T×T,ℝ)) (y : T) : C(T,ℝ) :=
  K.comp ⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩

def edgePortTest (K : C(T×T,ℝ)) (μ ν : ProbabilityMeasure T) : C(T,ℝ) where
  toFun y := reportDifference ν μ (freshSection K y)
  continuous_toFun := (reportDifference ν μ).continuous.comp
    (ContinuousMap.continuous_of_continuous_uncurry _ (K.continuous.comp continuous_swap))

omit [T2Space T] in
theorem edgePortTest_integral (K : C(T×T,ℝ)) (μ ν ρ : ProbabilityMeasure T) :
    (∫ y,edgePortTest K μ ν y ∂ρ.toMeasure) = compactEdgeMixed K ν ρ-compactEdgeMixed K μ ρ := by
  have h (a : ProbabilityMeasure T) : Integrable K (a.toMeasure.prod ρ.toMeasure) :=
    K.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold compactEdgeMixed
  rw [integral_prod_symm _ (h ν),integral_prod_symm _ (h μ)]
  exact integral_sub (h ν).integral_prod_right (h μ).integral_prod_right

private theorem compact_append_continuous (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (n : ℕ) : Continuous (fun z : T×(Fin n→T) => addedPortRead hk P u z.1 z.2) := by
  have H : Continuous (fun z : T×(Fin n→T) => @Fin.insertNth n (fun _ => T) 0 z.1 z.2) := by
    apply continuous_pi
    intro i
    refine Fin.succAboveCases 0 ?_ ?_ i
    · simpa only [Fin.insertNth_apply_same] using (continuous_fst : Continuous (Prod.fst : T×(Fin n→T)→T))
    · intro j
      simpa only [Fin.insertNth_apply_succAbove,Function.comp_def] using
        ((continuous_apply j).comp (continuous_snd : Continuous (Prod.snd : T×(Fin n→T)→(Fin n→T))))
  simpa only [actual_compact_added_port,Function.comp_def] using (compactStarRead hk P u (n+1)).continuous.comp H

theorem actual_compact_signed_push_at_degree (hk : 2≤k) (P : ColourFamily T k)
    (u : C(T,UnitInterval)) (μ ν : ProbabilityMeasure T) (hc : CompactBalance u P.P (reportDifference ν μ))
    {n : ℕ} (out : (Fin n → T) → T)
    (hp : ∀ y,scaledPrior (1/k) u (out y)=compactOldPrior hk u y)
    (hP : ∀ y a,(P.P a) (out y)=normalizedLetter (oldWord P.letter y) (some a)) :
    compactSignedPort hk P u μ ν n =
      ∫ y,compactOldRatio hk P u y * edgePortTest (compactColourKernel hk P u) μ ν (out y)
        ∂Measure.pi (fun _ : Fin n => μ.toMeasure) := by
  have hi (ρ : ProbabilityMeasure T) :
      Integrable (fun z : T×(Fin n→T) => addedPortRead hk P u z.1 z.2)
        (ρ.toMeasure.prod (Measure.pi (fun _ : Fin n => μ.toMeasure))) :=
    (compact_append_continuous hk P u n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold compactSignedPort compactConditionalPort
  rw [← integral_sub (hi ν).integral_prod_right (hi μ).integral_prod_right]
  simp_rw [real_compact_port_response hk P u μ ν hc]
  have he (y : Fin n → T) : compactOldEntropy hk P u y =
      freshSection (compactColourKernel hk P u) (out y) := by
    ext x
    change entropyMass (edgeRatio k (scaledPrior (1/k) u x) (compactOldPrior hk u y)
      (P.letter x).p (fun a => normalizedLetter (oldWord P.letter y) (some a))) = _
    rw [←hp y]
    simp_rw [← hP y]
    change entropyMass (edgeRatio k (scaledPrior (1/k) u x) (scaledPrior (1/k) u (out y))
      (P.letter x).p (fun a => P.P a (out y))) =
      entropyMass ((1-compactDot P.P (x,out y))/(1-geometricArg k (scaledPrior (1/k) u) (x,out y)))
    unfold edgeRatio dot base
    simp only [compactDot,FunLike.coe_sum,Finset.sum_apply,pairTensor,geometricArg,
      _root_.mul_apply,ContinuousMap.comp_apply,ContinuousMap.fst_apply,ContinuousMap.snd_apply,
      _root_.smul_apply,smul_eq_mul,ColourFamily.letter]
    ring
  simp_rw [he]
  rfl

theorem actual_compact_ER_push_variation (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) {d : ℝ} (hd : 0≤d)
    (hc : CompactBalance u P.P (reportDifference ν μ))
    (out : (n : ℕ) → (Fin n → T) → T)
    (hp : ∀ n y,scaledPrior (1/k) u (out n y)=compactOldPrior hk u y)
    (hP : ∀ n y a,(P.P a) (out n y)=normalizedLetter (oldWord P.letter y) (some a))
    (hPush : ∀ f : C(T,ℝ),
      (∑' n,poissonMass d n*(∫ y,compactOldRatio hk P u y*f (out n y)
        ∂Measure.pi (fun _ : Fin n => μ.toMeasure))) = ∫ x,f x ∂ν.toMeasure) :
    HasDerivWithinAt (continuousSelectorPoisson d μ ν (compactStarRead hk P u))
      (d*(compactEdgeMixed (compactColourKernel hk P u) ν ν - compactEdgeMixed (compactColourKernel hk P u) μ ν))
      (Set.Icc (0:ℝ) 1) 0 := by
  have H := actual_compact_ER_marked hk P u μ ν hd
  simp_rw [actual_compact_signed_push_at_degree hk P u μ ν hc (out _) (hp _) (hP _)] at H
  rw [hPush,edgePortTest_integral] at H
  exact H

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_compact_ER_push_variation