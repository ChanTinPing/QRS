module

public import Response.ERLower.QRSColourSelector
@[expose] public section

open scoped Classical BigOperators
open Finset MeasureTheory Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.ERLower.QRSColour

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [SecondCountableTopology T]

def selectorOrigin (b : Bool) : ℝ := if b then 0 else 1
def selectorVelocity (b : Bool) : ℝ := if b then 1 else -1

def selectorSegment (t : ℝ) : Probe.Law Bool where
  w b := if t∈Set.Icc (0:ℝ) 1 then selectorOrigin b+t*selectorVelocity b else selectorOrigin b
  nonneg b := by
    by_cases h : t∈Set.Icc (0:ℝ) 1
    · cases b <;> simp [h,selectorOrigin,selectorVelocity] <;> linarith [h.1,h.2]
    · cases b <;> simp [h,selectorOrigin]
  total := by
    rw [Fintype.sum_bool]
    split <;> simp [selectorOrigin,selectorVelocity]

theorem selector_segment_read {t : ℝ} (h : t∈Set.Icc (0:ℝ) 1) (b : Bool) :
    (selectorSegment t).w b=selectorOrigin b+t*selectorVelocity b := by
  unfold selectorSegment
  simp [h]

def twoLaws (μ ν : ProbabilityMeasure T) (b : Bool) :=
  if b then ν else μ

def continuousCondRead {n : ℕ} (μ ν : ProbabilityMeasure T) (F : C(Fin n → T,ℝ))
    (x : Fin n → Bool) :=
  ∫ y,F y ∂(selectedPhysical (fun _ => twoLaws μ ν) x).toMeasure

def continuousSelectorPoisson (d : ℝ) (μ ν : ProbabilityMeasure T)
    (F : (n : ℕ) → C(Fin n → T,ℝ)) (t : ℝ) :=
  ∑' n,poissonMass d n*
    (∫ x,F n x ∂Measure.pi (fun _ : Fin n => (selectorLaw (selectorSegment t) (twoLaws μ ν)).toMeasure))

theorem compact_selector_polynomial (μ ν : ProbabilityMeasure T) {n : ℕ}
    (F : C(Fin n → T,ℝ)) {s : ℝ} (hs : s∈Set.Icc (0:ℝ) 1) :
    (∫ x,F x ∂Measure.pi (fun _ : Fin n => (selectorLaw (selectorSegment s) (twoLaws μ ν)).toMeasure)) =
      iidResponse (continuousCondRead μ ν F) (fun b => selectorOrigin b+s*selectorVelocity b) := by
  rw [product_selectors_integral]
  unfold iidResponse selectorWeight continuousCondRead
  simp_rw [selector_segment_read hs]

theorem compact_selector_poisson_joint (μ ν : ProbabilityMeasure T)
    (F : (n : ℕ) → C(Fin n → T,ℝ)) {d B r : ℝ}
    (hd : 0≤d) (hB : 0≤B) (hr : 0≤r) (hF : ∀ n, ‖F n‖≤B*r^n) :
    HasDerivWithinAt (continuousSelectorPoisson d μ ν F)
      (∑' n,poissonMass d n*markedResponse (continuousCondRead μ ν (F n)) selectorOrigin selectorVelocity)
      (Set.Icc (0:ℝ) 1) 0 ∧
    Summable (fun n => poissonMass d n*markedResponse (continuousCondRead μ ν (F n)) selectorOrigin selectorVelocity) := by
  have hw (b : Bool) : |selectorOrigin b|+|selectorVelocity b|≤(2:ℝ) := by
    cases b <;> norm_num [selectorOrigin,selectorVelocity]
  have hR (n : ℕ) (q : Fin n → Bool) : |continuousCondRead μ ν (F n) q|≤B*r^n := by
    let ρ := selectedPhysical (fun _ => twoLaws μ ν) q
    have hh := norm_integral_le_of_norm_le_const (μ:=ρ.toMeasure) (f:=fun x => F n x)
      (Filter.Eventually.of_forall (fun x => ((F n).norm_coe_le_norm x).trans (hF n)))
    simpa [continuousCondRead,ρ,Real.norm_eq_abs] using hh
  have H := (poisson_response_deriv (fun n => continuousCondRead μ ν (F n)) selectorOrigin
    selectorVelocity hd (by norm_num) hB hr hw hR)
  have he (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      continuousSelectorPoisson d μ ν F t =
        ∑' n,poissonMass d n*iidResponse (continuousCondRead μ ν (F n))
          (fun b => selectorOrigin b+t*selectorVelocity b) := by
    unfold continuousSelectorPoisson
    simp_rw [compact_selector_polynomial μ ν (F _) ht]
  exact ⟨H.1.hasDerivWithinAt.congr (fun t ht => he t ht) (he 0 (by norm_num)),H.2⟩

theorem compact_selector_poisson_derivative (μ ν : ProbabilityMeasure T)
    (F : (n : ℕ) → C(Fin n → T,ℝ)) {d B r : ℝ}
    (hd : 0≤d) (hB : 0≤B) (hr : 0≤r) (hF : ∀ n, ‖F n‖≤B*r^n) :
    HasDerivWithinAt (continuousSelectorPoisson d μ ν F)
      (∑' n,poissonMass d n*markedResponse (continuousCondRead μ ν (F n)) selectorOrigin selectorVelocity)
      (Set.Icc (0:ℝ) 1) 0 := (compact_selector_poisson_joint μ ν F hd hB hr hF).1

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.compact_selector_poisson_derivative