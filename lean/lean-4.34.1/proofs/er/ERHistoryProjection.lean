module

public import ERWarningProjection
@[expose] public section

/-! Any projection preserving the joint history/scalar law also
preserves the law of each whole ordered list. No full-support
hypothesis is needed for either alphabet. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {n : ℕ} {J K : Type} [Fintype J] [Fintype K]

def first (p : J) (h : Fin n → J) : Fin (n+1) → J := Fin.cons p h

omit [Fintype J] [Fintype K] in
theorem first_tail (h : Fin (n+1) → J) : first (h 0) (tail 0 h) = h := by
  funext i
  cases i using Fin.cases <;> simp [first,tail]

omit [Fintype J] [Fintype K] in
theorem first_cont :
    Continuous (fun z : Inputs n × UnitInterval => first z.2 z.1) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp [first] <;> fun_prop

variable (ν : Probe.Law J) (U : J → ER.Law)

def integrateFirst (F : (Fin (n+1) → J) → Inputs (n+1) → ℝ)
    (h : Fin n → J) (u : Inputs n) :=
  avg ν (fun p => ∫ t, F (first p h) (first t u) ∂(U p).toMeasure)

omit [Fintype K] in
theorem integrateFirst_cont (F : (Fin (n+1) → J) → Inputs (n+1) → ℝ)
    (cf : ∀ h, Continuous (F h)) (h : Fin n → J) : Continuous (integrateFirst ν U F h) := by
  change Continuous (fun u : Inputs n => ∑ p, ν.w p *
    (∫ t, F (first p h) (first t u) ∂(U p).toMeasure))
  apply continuous_finsetSum
  intro p _
  have hc : Continuous (fun u : Inputs n => ∫ t, F (first p h) (first t u) ∂(U p).toMeasure) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := (U p).toMeasure) (f := fun u t => F (first p h) (first t u))
      ((cf _).comp first_cont) isCompact_univ
  exact continuous_const.mul hc

omit [Fintype K] in
theorem raw_cons (F : (Fin (n+1) → J) → Inputs (n+1) → ℝ) (cf : ∀ h, Continuous (F h)) :
    raw ν U F = raw ν U (integrateFirst ν U F) := by
  let G (p : J) (h : Fin n → J) (u : Inputs n) (t : UnitInterval) := F (first p h) (first t u)
  have cg (p h) : Continuous (fun z : Inputs n × UnitInterval => G p h z.1 z.2) :=
    (cf _).comp first_cont
  let L (p : J) (h : Fin n → J) (u : Inputs n) := ∫ t, G p h u t ∂(U p).toMeasure
  have cl (p h) : Continuous (L p h) := by
    unfold L
    simpa using continuous_parametric_integral_of_continuous
      (μ := (U p).toMeasure) (f := G p h) (cg p h) isCompact_univ
  let H (p : J) (h : Fin (n+1) → J) (u : Inputs (n+1)) :=
    if h 0 = p then G p (tail 0 h) (tail 0 u) (u 0) else 0
  have ch (p h) : Continuous (H p h) := by
    unfold H
    simp only [G,first_tail]
    split
    · exact cf _
    exact continuous_const
  have hsum (h u) : (∑ p, H p h u) = F h u := by simp [H,G,first_tail]
  have pick (p) : raw ν U (H p) = ν.w p * raw ν U (L p) :=
    raw_pick ν U 0 p (G p) (cg p)
  refine Eq.trans ?_ (raw_average ν U L cl)
  rw [avg]
  simp only [← pick]
  rw [← raw_sum ν U univ H ch]
  simp only [hsum]

variable (ρ : Probe.Law K) (V : K → ER.Law) (r : K → J)

def Projects := ∀ f : J → UnitInterval → ℝ, (∀ i, Continuous (f i)) →
  avg ρ (fun i => ∫ t, f (r i) t ∂(V i).toMeasure) =
    avg ν (fun i => ∫ t, f i t ∂(U i).toMeasure)

theorem project_list (pr : Projects ν U ρ V r)
    (F : (Fin n → J) → Inputs n → ℝ) (cf : ∀ h, Continuous (F h)) :
    raw ρ V (fun h => F (r ∘ h)) = raw ν U F := by
  induction n with
  | zero =>
    have eq (h : Fin 0 → J) (u : Inputs 0) : F h u = F Fin.elim0 Fin.elim0 := by
      rw [Subsingleton.elim h Fin.elim0,Subsingleton.elim u Fin.elim0]
    simp only [raw,eq]
    simp
  | succ n ih =>
    rw [raw_cons ρ V _ (fun h => cf (r ∘ h)),raw_cons ν U F cf,← ih _
      (integrateFirst_cont ν U F cf)]
    apply congrArg (raw ρ V)
    funext h u
    let g (i : J) (t : UnitInterval) := F (first i (r ∘ h)) (first t u)
    have cg (i) : Continuous (g i) := ((cf _).comp first_cont).comp
      (continuous_const.prodMk continuous_id)
    have eq (p) : r ∘ first p h = first (r p) (r ∘ h) := by
      funext i
      cases i using Fin.cases <;> simp [first]
    simp only [integrateFirst,eq]
    exact pr g cg

#print axioms project_list
end Response.ERLower.WordKernel
