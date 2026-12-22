module

public import CriticalQueryTrueResidualForestNativeCorePlantedCanvasCompare
@[expose] public section

/-! Global packet mixture of the same finite labelled cyclic-decoration
readout. The two genuine errors are already averaged on the planted slice;
there is no multiplication by the number of possible stopped tapes. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section

theorem forest_path_mean_apply_finite_kernel {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq A] (P : FiniteLaw S) (K : S→FiniteLaw A) (u : A→ℝ) :
    pathMean (applyFiniteRandomKernel P K) u=pathMean P (fun s=>pathMean (K s) u) := by
  unfold applyFiniteRandomKernel
  rw [pathMean_mapLaw,pathMean_join_exact]
  rfl

theorem forest_apply_finite_kernel_join {X Y A : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [DecidableEq A] (P : FiniteLaw X) (Q : X→FiniteLaw Y)
    (K : X×Y→FiniteLaw A) :
    applyFiniteRandomKernel (join P Q) K=
      applyFiniteRandomKernel P (fun x=>applyFiniteRandomKernel (Q x) (fun y=>K (x,y))) := by
  apply finite_law_eq_of_path_means
  intro u
  rw [forest_path_mean_apply_finite_kernel,forest_path_mean_apply_finite_kernel,pathMean_join_exact]
  unfold pathMean
  apply sum_congr rfl
  intro x _
  congr 1
  exact (forest_path_mean_apply_finite_kernel (Q x) (fun y=>K (x,y)) u).symm

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]

set_option maxHeartbeats 2500000 in
omit [DecidableEq Ω] in
theorem forest_planted_actual_packet_labelled_comparison
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (K : Ω→Finset V) (k : Ω→ℕ) (hk : ∀ ω,k ω≤((univ:Finset V)\K ω).card)
    (Δ B W n r : ℕ) (d : V) (hR : ∀ ω,(K ω).card+k ω=r)
    (hΔ : ∀ x,(neighbors G x).card≤Δ) (hCap : Δ≤W+2)
    (hB : ∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)
    (N : ℝ) (hN : 0<N)
    (hPop : ∀ ω,N+(n:ℝ)*(Δ:ℝ)≤(((univ:Finset V)\K ω).card:ℝ)) :
    let T := fun ω=>forestPlantedCursor (K ω) (k ω) (hk ω)
    let Q := fun ω=>mapLaw (pathLaw
      (actualJointView (trueComponentKernel G (T ω))
        (fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount W)) [] n) (mapPath Prod.fst n)
    let D := fun z : Ω×Path (Option (Fin (W+3))) n =>
      forestPlantedCoreCanvasRelabel
        (forestPlantedCoreCanvas r W n (forestPlantedPacketRootPairs G K d z.1) (K z.1).card z.2)
    let physical := fun ω=>applyFiniteRandomKernel (retainedSliceLaw (univ\K ω) (k ω) (hk ω))
      (fun X=>forestPlantedPhysicalCanvasKernel G (K ω) X (k ω) n r (hk ω) d)
    halfMassL1 (applyFiniteRandomKernel (join P Q) D) (applyFiniteRandomKernel P physical)≤
      pathMean P (fun ω=>sliceMean (univ\K ω) (k ω) (fun X=>
        if n<(forestPlantedReachSet G (K ω∪X) (K ω)).card then (1:ℝ) else 0))+
          (n:ℝ)*((n:ℝ)*(B:ℝ)*((r:ℝ)/N)) := by
  classical
  intro T Q D physical
  rw [forest_apply_finite_kernel_join P Q D]
  unfold applyFiniteRandomKernel
  apply (halfMassL1_mapLaw_contraction _ _ _).trans
  apply (halfMassL1_join P P _ _).trans
  have hZero : halfMassL1 P P=0 := by simp [halfMassL1]
  rw [hZero,zero_add]
  let E := fun ω=>sliceMean (univ\K ω) (k ω) (fun X=>
    if n<(forestPlantedReachSet G (K ω∪X) (K ω)).card then (1:ℝ) else 0)
  let c := (n:ℝ)*((n:ℝ)*(B:ℝ)*((r:ℝ)/N))
  have hEach (ω : Ω) : halfMassL1
      (applyFiniteRandomKernel (Q ω) (fun y=>D (ω,y))) (physical ω)≤E ω+c := by
    have hp := forest_planted_actual_canvas_comparison G hTF (K ω) (k ω) Δ B W n r (hk ω)
      (hR ω) d hΔ hCap hB N hN (hPop ω)
    have hkr : (k ω:ℝ)≤r := by exact_mod_cast (show k ω≤r by have h:=hR ω; omega)
    have hQuo := div_le_div_of_nonneg_right hkr hN.le
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQuo
      (by positivity : 0≤(n:ℝ)*B)) (Nat.cast_nonneg n)
    exact hp.trans (add_le_add_right h _)
  have hAvg : pathMean P (fun ω=>E ω+c)=pathMean P E+c := by
    unfold pathMean
    simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul]
  apply le_trans _ hAvg.le
  unfold pathMean
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (hEach x) (P.nonneg x)

#print axioms forest_planted_actual_packet_labelled_comparison
end
end JSP960.CriticalQuery.FixedSample
