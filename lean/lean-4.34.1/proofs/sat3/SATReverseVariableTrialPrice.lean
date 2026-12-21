module

public import SATReverseVariableBatch
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}

open SAT.Reflection

theorem line_draw {U : Type} [MeasurableSpace U] (μ : Fin m → Measure U)
    (η : Fin n → Measure U) [∀ i,IsProbabilityMeasure (μ i)] [∀ j,IsProbabilityMeasure (η j)]
    (ζ : Fin (n+m) → Measure U) [∀ i,IsProbabilityMeasure (ζ i)]
    (hL : ∀ i,ζ (Fin.castAdd m i) = η i) (hR : ∀ j,ζ (Fin.natAdd n j) = μ j) :
    MeasurePreserving (fun z : (Fin m → U) × (Fin n → U)=>Fin.addCases z.2 z.1)
      ((Measure.pi μ).prod (Measure.pi η)) (Measure.pi ζ) := by
  let g : (Fin m → U) × (Fin n → U) → Fin (n+m) → U := fun z=>Fin.addCases z.2 z.1
  have hg : Measurable g := by
    apply measurable_pi_iff.mpr
    intro i
    induction i using Fin.addCases with
    | left k => simp only [g,Fin.addCases_left];fun_prop
    | right k => simp only [g,Fin.addCases_right];fun_prop
  refine ⟨hg,(Measure.pi_eq ?_).symm⟩
  intro s hs
  have h : g ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (s ∘ Fin.natAdd n)) ×ˢ (Set.univ.pi (s ∘ Fin.castAdd m)) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ_pi,Function.comp_apply,g]
    constructor
    · exact fun h=>⟨fun i=>by simpa using h (Fin.natAdd n i),fun i=>by simpa using h (Fin.castAdd m i)⟩
    · rintro ⟨a,b⟩ i
      induction i using Fin.addCases with
      | left k => simpa using b k
      | right k => simpa using a k
  rw [Measure.map_apply hg (MeasurableSet.univ_pi hs),h,Measure.prod_prod,Measure.pi_pi,
    Measure.pi_pi,Fin.prod_univ_add]
  simp only [hL,hR,Function.comp_apply]
  exact mul_comm _ _

def vTrialPrice (B : CPost K κ) (x : rawPair m n) :=
  ∫ u, charged (vBook B (x,u)) ∂vKernel K m n x

theorem vTrialPrice_meas (B : CPost K κ) (m n : ℕ) :
    Measurable (vTrialPrice (m:=m) (n:=n) B) :=
  ((charged_meas.comp (vBook_law B m n).measurable).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=vKernel K m n)).measurable

theorem vTrialPrice_int (B : CPost K κ) (m n : ℕ) :
    Integrable (vTrialPrice B) (pairLaw m n) := by
  have hi := vBook_int B m n
  have ha := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  exact ha.2.mono' (vTrialPrice_meas B m n).aestronglyMeasurable
    (.of_forall fun _=>norm_integral_le_integral_norm _)

theorem vTrialPrice_eq (B : CPost K κ) (m n : ℕ) :
    (∫ x,vTrialPrice B x ∂pairLaw m n) =
      SAT.fee (stepLaw (invLaw κ) m) (stepLaw (invLaw κ) n) := by
  change _ = ∫ p,charged p ∂SAT.coupled (stepLaw (invLaw κ) m) (stepLaw (invLaw κ) n)
  rw [←(vBook_law B m n).map_eq,integral_map (vBook_law B m n).measurable.aemeasurable
    charged_meas.aestronglyMeasurable]
  exact (Measure.integral_compProd (vBook_int B m n)).symm

set_option maxHeartbeats 650000 in
theorem vTrialPrice_actual (B : CPost K κ) (x : rawPair m n) (hx : vGood B x) :
    vTrialPrice B x = (vTrial B x hx).price id (vMask m n) := by
  let R := mixKernel Cprior_meas K.c_meas
  have h := line_draw (fun i=>R (x.1 i)) (fun i=>R (x.2 i)) (fun i=>R (vLine x i))
    (fun i=>by simp [vLine]) (fun i=>by simp [vLine])
  let f := fun u : Fin (n+m) → Q d => SATGraph.cash
    (Trial.partition id (vMask m n) (fun i=>B.post (vLine x i) (u i)) /
      Trial.partition id (vMask m n) (Cprior ∘ vLine x))
  have hf : Measurable f := by
    have hm (i : Fin (n+m)) : Measurable (fun u : Fin (n+m) → Q d=>B.post (vLine x i) (u i)) :=
      (hx.cells i).read.comp (measurable_pi_apply i)
    unfold f SATGraph.cash Trial.partition Trial.weights
    have hh (i : Fin (n+m)) (b : Bool) := (wt_meas b).comp (hm i)
    fun_prop
  change _ = ∫ u,f u ∂Measure.pi (fun i=>R (vLine x i))
  rw [←h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  unfold vTrialPrice vKernel
  rw [Kernel.parallelComp_apply]
  refine integral_congr_ae (ae_of_all _ fun u=>?_)
  simp only [f,v_partition,vLine,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
  rfl

#print axioms vTrialPrice_eq
#print axioms vTrialPrice_actual
end Response.SATModel.ReverseReport.Cavity
