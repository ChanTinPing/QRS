module

public import Response.ERLower.QRSColourCompactPhysical
@[expose] public section

/-! Strictness for a compact (not necessarily finite or discrete)
physical prior–posterior report; the only zero direction is equality
of the actual laws when those features separate report points. -/
open scoped Classical BigOperators
open MeasureTheory Real Finset Response.ER
noncomputable section
namespace Response.ERLower.QRSColour

variable {T A : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
  [MeasurableSpace T] [BorelSpace T] [TopologicalSpace.PseudoMetrizableSpace T]
  [BorelSpace (T×T)] [Fintype A]

def reportCoordinate (p : C(T,ℝ)) (P : A → C(T,ℝ)) : Option A → C(T,ℝ)
  | none => p
  | some a => P a

omit [CompactSpace T] [T2Space T] [MeasurableSpace T] [BorelSpace T]
  [TopologicalSpace.PseudoMetrizableSpace T] [BorelSpace (T×T)] [Fintype A] in
theorem word_monomial (P : A → C(T,ℝ)) (d : A → ℕ) (s : Finset A) :
    ∃ w : List A, (w.map P).prod=∏ a∈s,(P a)^(d a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | insert a s ha ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨List.replicate (d a) a ++ w,?_⟩
    rw [List.map_append,List.prod_append,hw,prod_insert ha]
    simp

theorem actual_compact_edge_strict (μ ν : ProbabilityMeasure T) (K b : ℝ)
    (hK : 0<K) (hb : 0≤b) (hr : K*b*b<1)
    (u : C(T,UnitInterval)) (P : A → C(T,ℝ))
    (hP : ∀ a x,0≤P a x) (hPs : ∀ x, ∑ a,P a x≤1)
    (hc : CompactBalance u P (reportDifference μ ν))
    (hsep : ∀ ⦃x y : T⦄, x≠y → ∃ i, reportCoordinate (scaledPrior b u) P i x≠
      reportCoordinate (scaledPrior b u) P i y)
    (hdiff : μ≠ν) :
    0<doubleReportDifference μ ν (actualCompactKernel (compactDot P) (geometricArg K (scaledPrior b u))
      (fun z => (scaled_geometric_mem K b hK.le hb u z).2.trans_lt hr)) := by
  by_contra hneg
  apply hdiff
  let p := scaledPrior b u
  let δ := reportDifference μ ν
  have hpow (t : ℕ) : δ (p^t)=0 := by
    let f : C(UnitInterval,ℝ) := ⟨fun y => (b*(y:ℝ))^t,
      (continuous_const.mul continuous_subtypeVal).pow t⟩
    have h : p^t=f.comp u := by ext x; rfl
    rw [h]
    exact hc.mass f
  have hlin (t : ℕ) (a : A) : δ (p^t*P a)=0 := by
    let f : C(UnitInterval,ℝ) := ⟨fun y => (b*(y:ℝ))^t,
      (continuous_const.mul continuous_subtypeVal).pow t⟩
    have h : p^t=f.comp u := by ext x; rfl
    rw [h]
    exact hc.colour f a
  have hhigh {j t : ℕ} (w : Fin (j+2) → A) : δ (compactMixedTerm p P t w)=0 := by
    by_contra H
    exact hneg (actual_compact_edge_positive_moment μ ν K b hK hb hr u P hP hPs hc H)
  have hword (t : ℕ) (L : List A) : δ (p^t*(L.map P).prod)=0 := by
    rcases L with _ | ⟨a,L⟩
    · simpa using hpow t
    · rcases L with _ | ⟨b,L⟩
      · simpa using hlin t a
      · let w : Fin (L.length+2) → A := fun j => (a::b::L).get j
        have H := congrArg (fun q : List A => (q.map P).prod) (List.ofFn_get (a::b::L))
        simp only [List.map_ofFn,List.prod_ofFn] at H
        rw [← H]
        exact hhigh w
  apply compact_report_ext μ ν (reportCoordinate p P) hsep
  intro d
  have hmon :
      (∏ z∈d.support, (reportCoordinate p P z) ^ d z) =
        p^(d none)*(∏ a : A,(P a)^(d (some a))) := by
    rw [prod_subset (s₁:=d.support) (s₂:=univ) (f:=fun z => (reportCoordinate p P z)^d z)
      (subset_univ _) (fun z _ hz => by simp [Finsupp.notMem_support_iff.mp hz])]
    simp only [Fintype.prod_option,reportCoordinate]
  obtain ⟨L,hL⟩ := word_monomial P (fun a => d (some a)) univ
  rw [← hL] at hmon
  have h (x : T) : monomialRead (reportCoordinate p P) d x =
      (p^(d none)*(L.map P).prod) x := by
    have H := congrArg (fun f : C(T,ℝ) => f x) hmon
    simpa only [_root_.prod_apply,_root_.pow_apply,monomialRead] using H
  simp_rw [h]
  exact sub_eq_zero.mp (hword _ _)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_compact_edge_strict