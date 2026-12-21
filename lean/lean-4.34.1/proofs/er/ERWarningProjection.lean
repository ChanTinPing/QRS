module

public import ERWarningInput
@[expose] public section

/-! Forgetting iid input histories leaves the iid scalar list law. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {n : ℕ} {J : Type} [Fintype J] (ν : Probe.Law J) (U : J → ER.Law)

def Mixture (P : ER.Law) := ∀ f : UnitInterval → ℝ, Continuous f →
  avg ν (fun i => ∫ t, f t ∂(U i).toMeasure) = ∫ t, f t ∂P.toMeasure

theorem raw_average (F : J → (Fin n → J) → Inputs n → ℝ)
    (cf : ∀ i h, Continuous (F i h)) :
    avg ν (fun p => raw ν U (F p)) =
      raw ν U (fun h u => avg ν (fun p => F p h u)) := by
  rw [avg]
  simp only [← raw_scale]
  exact (raw_sum ν U univ (fun i h u => ν.w i * F i h u)
    (fun i h => continuous_const.mul (cf i h))).symm

theorem raw_project {P : ER.Law} (mix : Mixture ν U P)
    (F : Inputs n → ℝ) (cf : Continuous F) :
    raw ν U (fun _ u => F u) = ∫ u, F u ∂listLaw P n := by
  induction n with
  | zero =>
    have eq (u : Inputs 0) : F u = F Fin.elim0 := congrArg F (Subsingleton.elim _ _)
    have h : IsProbabilityMeasure (listLaw P 0) := by unfold listLaw; infer_instance
    simp only [eq,raw_const]
    simp
  | succ n ih =>
    let G (u : Inputs n) (t : UnitInterval) := F (Fin.cons t u)
    have cg : Continuous (fun z : Inputs n × UnitInterval => G z.1 z.2) := by
      apply cf.comp (f:=fun z : Inputs n × UnitInterval => Fin.cons z.2 z.1)
      apply continuous_pi
      intro i
      cases i using Fin.cases with
      | zero => simp; fun_prop
      | succ i => simp; fun_prop
    have split (u : Inputs (n+1)) : G (tail 0 u) (u 0) = F u := by
      unfold G
      congr 1
      funext i
      cases i using Fin.cases <;> simp [tail]
    let L (Q : ER.Law) (u : Inputs n) := ∫ t, G u t ∂Q.toMeasure
    have cl (Q) : Continuous (L Q) := by
      unfold L
      simpa using continuous_parametric_integral_of_continuous
        (μ := Q.toMeasure) (f := G) cg isCompact_univ
    let H (p : J) (h : Fin (n+1) → J) (u : Inputs (n+1)) :=
      if h 0 = p then G (tail 0 u) (u 0) else 0
    have ch (p h) : Continuous (H p h) := by
      unfold H
      simp only [split]
      split
      · exact cf
      exact continuous_const
    have hsum (h u) : (∑ p, H p h u) = F u := by simp [H,split]
    have pick (p) : raw ν U (H p) = ν.w p * raw ν U (fun _ u => L (U p) u) :=
      raw_pick ν U 0 p (fun _ => G) (fun _ => cg)
    have first : raw ν U (fun _ u => F u) = raw ν U (fun _ u => L P u) := by
      have sub (u) : avg ν (fun p => L (U p) u) = L P u :=
        mix (G u) (cg.comp (continuous_const.prodMk continuous_id))
      refine Eq.trans ?_ ((raw_average ν U (fun p _ u => L (U p) u) (fun p _ => cl _)).trans ?_)
      · rw [avg]
        simp only [← pick]
        rw [← raw_sum ν U univ H ch]
        simp only [hsum]
      simp only [sub]
    rw [first,ih _ (cl P)]
    have drop := split_scalar (fun _ : Unit => P) (fun _ : Fin (n+1) => ()) 0 G cg
    simp only [split,ER.joint,ProbabilityMeasure.toMeasure_pi,Function.comp_apply] at drop
    exact drop.symm

#print axioms raw_project
end Response.ERLower.WordKernel
