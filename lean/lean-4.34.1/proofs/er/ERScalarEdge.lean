module

public import ERScalarCompatibility
public import ERScalarDouble
public import ERScalarCancel
@[expose] public section

/-! Identification of the actual relative edge price with the
compact two-input compatibility kernel. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology ENNReal
open QRSColour

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

variable (strict : K.strict)

local instance : IsProbabilityMeasure Γ.val := Γ.property

theorem pair_read (f : C(Chart.T k × Chart.T k,ℝ)) :
    (∫ y, f y ∂independentInputs hd hk H t K strict) =
      avg (barePair H) (fun i => ∫ u, ∫ q, edgeDensity hd hk H t K i (u,q) *
        f (edgeView hd hk H t K strict i (u,q)) ∂Draw Γ 2 ∂scalarPair H i) := by
  have nn (i : H.J × H.J) (z) : 0 ≤ edgeDensity hd hk H t K i z :=
    mul_nonneg (slot_pos hd hk H t K strict i.1 z.1.1 _).le
      (slot_pos hd hk H t K strict i.2 z.1.2 _).le
  have inj : ∀ x y, (∀ b, atEnd k b x = atEnd k b y) → x = y :=
    fun x y h => Prod.ext (h false) (h true)
  refine (Chart.test_eq hk _ _ _ _ _ _ inj nn (pure_pair hd hk H t K strict) f).trans ?_
  exact congrArg (avg _) (funext fun i => edge_split hd hk H t K strict i f)

theorem density_pair (i : H.J × H.J) (u : Scalars) (q) :
    edgeDensity hd hk H t K i (u,q) = baseDensity (pairBase hd hk H t K i u) q := by
  rw [baseDensity,← finTwoEquiv.symm.prod_comp,Fintype.prod_bool,mul_comm]
  simp only [pairBase,Equiv.apply_symm_apply,Bool.false_eq_true,↓reduceIte]
  rfl

set_option maxHeartbeats 600000 in
theorem edge_ratio (i : H.J × H.J) (u : Scalars) (q : Fin 2 → Posterior (Letters hd hk H)) :
    compactColourKernel hk (Chart.col k) (Chart.u k) (edgeView hd hk H t K strict i (u,q)) =
    SATGraph.cash (Information.total (Information.weight K
      (Information.observe (directPair hd hk H t i) (edgeLaw hk u)) q) /
      baseDensity (pairBase hd hk H t K i u) q) := by
  change compactColourKernel hk (Chart.col k) (Chart.u k)
    (view hd hk H t K strict i.1 u.1 (q (finTwoEquiv.symm false)),
      view hd hk H t K strict i.2 u.2 (q (finTwoEquiv.symm true))) = _
  rw [kernel_eq]
  apply congrArg SATGraph.cash
  simp only [Information.total,sum_div]
  apply sum_congr rfl
  intro w _
  simp only [Information.weight,Information.observe,edgeLaw,omega,view_letter,bayes,Reader.likelihood,
    baseDensity,← finTwoEquiv.symm.prod_comp,Fintype.prod_bool,directPair,pairBase,
    Equiv.apply_symm_apply,Bool.false_eq_true,↓reduceIte]
  ring!

theorem edge_chart :
    compactEdgeMixed (compactColourKernel hk (Chart.col k) (Chart.u k))
      (inputLaw hd hk H t K strict) (inputLaw hd hk H t K strict) = edgePay hd hk H t K := by
  refine (pair_read hd hk H t K strict (compactColourKernel hk (Chart.col k) (Chart.u k))).trans ?_
  unfold edgePay relEdge Information.relativePrice
  simp only [edge_ratio,density_pair]

#print axioms edge_chart
end Response.ERLower.WordKernel
