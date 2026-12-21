module

public import ERScalarBalanced
public import ERChartRead
public import ERScalarPrices
@[expose] public section

/-! Independent compact inputs for the two endpoints, in the order
of the actual Boolean request layout. -/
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

abbrev EdgeSamples := Scalars × (Fin 2 → Posterior (Letters hd hk H))

def edgeMeasure (i : H.J × H.J) : Measure (EdgeSamples hd hk H) :=
  (scalarPair H i).prod (Draw Γ 2)

instance edgeMeasure_prob (i : H.J × H.J) :
    IsProbabilityMeasure (edgeMeasure hd hk H (Γ:=Γ) i) := by
  unfold edgeMeasure
  infer_instance

def atEnd (k : ℕ) (b : Bool) : C(Chart.T k × Chart.T k,Chart.T k) :=
  if b then ContinuousMap.snd else ContinuousMap.fst

def slotMap (i : H.J) : C(Sample hd hk H,ℝ) :=
  ⟨fun z => slot hd hk H t K i z.1 z.2,slot_cont hd hk H t K i⟩

def viewMap (i : H.J) : C(Sample hd hk H,Chart.T k) :=
  ⟨fun z => view hd hk H t K strict i z.1 z.2,view_cont hd hk H t K strict i⟩

def leftSample : C(EdgeSamples hd hk H,Sample hd hk H) :=
  ⟨fun z => (z.1.1,z.2 (finTwoEquiv.symm false)),by fun_prop⟩

def rightSample : C(EdgeSamples hd hk H,Sample hd hk H) :=
  ⟨fun z => (z.1.2,z.2 (finTwoEquiv.symm true)),by fun_prop⟩

def edgeDensity (i : H.J × H.J) : C(EdgeSamples hd hk H,ℝ) :=
  (slotMap hd hk H t K i.1).comp (leftSample hd hk H) *
    (slotMap hd hk H t K i.2).comp (rightSample hd hk H)

def edgeView (i : H.J × H.J) : C(EdgeSamples hd hk H,Chart.T k × Chart.T k) :=
  ((viewMap hd hk H t K strict i.1).comp (leftSample hd hk H)).prodMk
    ((viewMap hd hk H t K strict i.2).comp (rightSample hd hk H))

theorem edge_split (i : H.J × H.J) (f : C(Chart.T k × Chart.T k,ℝ)) :
    (∫ z, edgeDensity hd hk H t K i z * f (edgeView hd hk H t K strict i z)
      ∂edgeMeasure hd hk H (Γ:=Γ) i) =
    ∫ u, ∫ q, edgeDensity hd hk H t K i (u,q) * f (edgeView hd hk H t K strict i (u,q))
      ∂Draw Γ 2 ∂scalarPair H i := by
  have c : Continuous (fun z =>
      edgeDensity hd hk H t K i z * f (edgeView hd hk H t K strict i z)) :=
    (edgeDensity hd hk H t K i).continuous.mul
      (f.continuous.comp (edgeView hd hk H t K strict i).continuous)
  exact integral_prod _ (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem two_reads (f g : Posterior (Letters hd hk H) → ℝ) :
    (∫ q, f (q (finTwoEquiv.symm false)) * g (q (finTwoEquiv.symm true)) ∂Draw Γ 2) =
      (∫ x, f x ∂Γ.val) * ∫ y, g y ∂Γ.val := by
  let w (i : Fin 2) := if finTwoEquiv i then g else f
  have e (q : Fin 2 → Posterior (Letters hd hk H)) :
      f (q (finTwoEquiv.symm false)) * g (q (finTwoEquiv.symm true)) = ∏ i, w i (q i) := by
    rw [← finTwoEquiv.symm.prod_comp,Fintype.prod_bool]
    simp [w,mul_comm]
  simp_rw [e]
  unfold Information.Draw
  rw [integral_fintype_prod_eq_prod w,← finTwoEquiv.symm.prod_comp,Fintype.prod_bool]
  simp [w,mul_comm]

abbrev independentInputs :=
  (inputLaw hd hk H t K strict).toMeasure.prod (inputLaw hd hk H t K strict).toMeasure

set_option maxHeartbeats 600000 in
theorem pure_pair (r : ℝ) (f : Bool → C(Chart.T k,ℝ)) :
    (∫ y, Chart.productTest (atEnd k) r f y ∂independentInputs hd hk H t K strict) =
    Chart.observeTest (barePair H) (edgeMeasure hd hk H (Γ:=Γ)) (edgeDensity hd hk H t K)
      (edgeView hd hk H t K strict) (Chart.productTest (atEnd k) r f) := by
  let R := readTest hd hk H t K strict
  have split (i : H.J × H.J) (u : Scalars) (q : Fin 2 → Posterior (Letters hd hk H)) :
      edgeDensity hd hk H t K i (u,q) *
      Chart.productTest (atEnd k) r f (edgeView hd hk H t K strict i (u,q)) =
        r * (R i.1 (f false) u.1 (q (finTwoEquiv.symm false)) *
          R i.2 (f true) u.2 (q (finTwoEquiv.symm true))) := by
    rw [Chart.productTest]
    simp only [ContinuousMap.coe_mk,Fintype.prod_bool]
    change (_ * _) * (r * (f true _ * f false _)) = _
    unfold R readTest
    ring!
  have left : (∫ y, Chart.productTest (atEnd k) r f y ∂independentInputs hd hk H t K strict) =
      r * ((∫ x, f false x ∂(inputLaw hd hk H t K strict).toMeasure) *
        ∫ y, f true y ∂(inputLaw hd hk H t K strict).toMeasure) := by
    simp only [Chart.productTest,ContinuousMap.coe_mk,Fintype.prod_bool,atEnd,
      Bool.false_eq_true,↓reduceIte,ContinuousMap.fst_apply,ContinuousMap.snd_apply]
    simp_rw [mul_comm (f true _) (f false _)]
    rw [integral_const_mul,integral_prod_mul]
  rw [left,input_read,input_read,Chart.observeTest,barePair,SATGraph.avg_joint]
  simp_rw [edge_split,split,integral_const_mul,two_reads]
  simp only [scalarPair,Probe.scale]
  congr 1
  rw [← scale_right]
  apply congrArg (avg _)
  funext i
  rw [← Probe.scale]
  apply congrArg (avg _)
  funext j
  exact (integral_prod_mul (fun s => ∫ q, R i (f false) s q ∂Γ.val)
    (fun s => ∫ q, R j (f true) s q ∂Γ.val)).symm

#print axioms pure_pair
end Response.ERLower.WordKernel
