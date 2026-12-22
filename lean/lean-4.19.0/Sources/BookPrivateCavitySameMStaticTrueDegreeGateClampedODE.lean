module

public import BookPrivateCavitySameMStaticTrueDegreeGateClamped
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def Catalog.degreeGateIncidenceWeight (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) (i : C.GateMark) := C.degreeGateChildWeight τ a i.1.1 i.1.2

def Catalog.degreeGateCavityForce (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (τ : T) (a : ℝ≥0∞) (h : ℝ) (Z : ℝ→E→ℝ) (U : ℝ→C.GateMark→ℝ) (s : ℝ) (e : E) : ℝ :=
  let R := C.degreeGateIncidence H;
  -(∑ i∈R.faces e,(C.degreeGateIncidenceWeight τ a i-1)*
    cavityFaceWeight (Z s (R.left i)) (Z s (R.right i)) (U s (R.selfMark i))
      (U s (R.leftMark i)) (U s (R.rightMark i)))/h

omit [Fintype E] [Fintype T] in
theorem degree_gate_force_split (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (τ : T) (a : ℝ≥0∞) (h : ℝ) (Z : ℝ→E→ℝ) (U : ℝ→C.GateMark→ℝ) (s : ℝ) (e : E) :
    let R := C.degreeGateIncidence H
    let f := fun i=>cavityFaceWeight (Z s (R.left i)) (Z s (R.right i)) (U s (R.selfMark i))
      (U s (R.leftMark i)) (U s (R.rightMark i))
    1-(∑ i∈R.faces e,f i)/h+C.degreeGateCavityForce H τ a h Z U s e =
      1-h⁻¹*(∑ i∈R.faces e,C.degreeGateIncidenceWeight τ a i*f i) := by
  intro R f
  unfold Catalog.degreeGateCavityForce
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib,div_eq_mul_inv]
  ring

theorem degree_gate_clamped_ode (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] {B : ℝ} (hB₀ : 0≤B) (hB : ∀ e,(C.offers e).card≤B)
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (h S s : ℝ) (hh : 0<h) (hCut : S<degreeGateNormHorizon h) (hs : s∈Ioo 0 S) :
    let R := C.degreeGateIncidence H
    let Z := C.degreeGateCavityZ M h S
    let U := C.degreeGateCavityU M h S
    let F := C.degreeGateCavityForce H τ a h Z U
    (HasDerivAt Z (fun e=>1-(∑ i∈R.faces e,cavityFaceWeight (Z s (R.left i)) (Z s (R.right i))
        (U s (R.selfMark i)) (U s (R.leftMark i)) (U s (R.rightMark i)))/h+F s e) s) ∧
    (∀ i,HasDerivAt (fun t=>U t i) (C.degreeGateIncidenceWeight τ a i*R.inside h Z U i s) s) := by
  intro R Z U F
  have hClamp := degree_gate_windowClamp_eq (Ioo_subset_Icc_self hs)
  have hEq : ∀ᶠ t in 𝓝 s,degreeGateWindowClamp S t=t := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact degree_gate_windowClamp_eq (Ioo_subset_Icc_self ht)
  have ht : degreeGateTime h s∈Set.Ioo (0:ℝ) 1 :=
    degree_gate_normal_time_interval h s hh ⟨hs.1,hs.2.trans hCut⟩
  constructor
  · apply hasDerivAt_pi.mpr
    intro e
    rw [degree_gate_force_split C H τ a h Z U s e]
    have hZ := degree_gate_normalized_log_hasDerivAt C τ a hB₀ hB M hM h s hh ht e (H e)
    have hZE : (C.degreeGateNormalLog M h e)=ᶠ[𝓝 s] (fun t=>Z t e) :=
      hEq.mono (fun t h=>by simp [Z,Catalog.degreeGateCavityZ,h])
    dsimp only at hZ
    convert hZ.congr_of_eventuallyEq hZE.symm using 1
    congr 2
    rw [degree_gate_incidence_sum C H]
    simp [Catalog.degreeGateIncidence,Catalog.degreeGateIncidenceWeight,cavityFaceWeight,Z,U,
      Catalog.degreeGateCavityZ,Catalog.degreeGateCavityU,hClamp]
    exact Finset.sum_attach (C.offers e) (fun q=>
      C.degreeGateChildWeight τ a e q *
        (Real.exp (C.degreeGateNormalLog M h (C.left e q) s+C.degreeGateNormalLog M h (C.right e q) s)/
          ((1-degreeGateNormalHit M h e q s)*(1-degreeGateNormalHit M h (C.left e q) q s)*
            (1-degreeGateNormalHit M h (C.right e q) q s))))
  · intro i
    have hI := degree_gate_normalized_hit_hasDerivAt C τ a hB₀ hB M hM h s hh ht i.1.1 i.1.2
      (H _ _ i.2).1 (H _ _ i.2).2
    dsimp only at hI
    have hIE : degreeGateNormalHit M h i.1.1 i.1.2=ᶠ[𝓝 s] (fun t=>U t i) :=
      hEq.mono (fun t h=>by simp [U,Catalog.degreeGateCavityU,h])
    convert hI.congr_of_eventuallyEq hIE.symm using 1
    simp [PrivateIncidence.inside,Catalog.degreeGateIncidence,Catalog.degreeGateIncidenceWeight,
      cavityChildWeight,Z,U,Catalog.degreeGateCavityZ,Catalog.degreeGateCavityU,hClamp,R,div_eq_mul_inv]
    ring

end
end JSP960.BookPrivateCavity
