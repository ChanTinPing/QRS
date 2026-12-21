module


public import BookPrivateCavitySameMStaticObservedFullKeep
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators Topology
open Filter Reservoir

set_option maxHeartbeats 650000 in
theorem fullKeep_loss_eventually
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop)
    (P : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ)
    (hP : ∀ i G,0≤P i G) (hMass : ∀ i,∑ G,P i G≤1) (L : ℕ)
    (C : ℝ) (hC : 0≤C)
    (hCycle : ∀ᶠ i in atTop,∀ j∈Finset.Icc 3 (2*L+2),∀ f : Fin j↪(W i⊕Bool),
      weightedTest (P i) (fun G=>closedCycleInjectionB (fullNeighbors G.1) f) ≤
        C*((staticGlobalDegreeCap (Fintype.card (W i)):ℝ)/(Fintype.card (W i⊕Bool):ℝ))^j) :
    ∀ᶠ i in atTop,
      let n : ℝ := Fintype.card (W i)
      weightedTest (staticCommonMass (P i)) (fun G=> !actualStaticFullKeep L G)≤
        weightedTest (P i) (fun G=> !staticGlobalMainGateB G) +
        (4*(4*(200*Real.exp 4)*(13/10)))*n^(-61:ℝ) +
        (4*(200*Real.exp 4)*forestMomentConst 384)/n +
        (16*(200*Real.exp 4)*singleSeedMomentConst 128)*n^(-3/2:ℝ) +
        weightedTest (P i) (fun G=> !actualStaticFormalCodegreeCap L G) +
        ((Finset.Icc 3 (2*L+2)).card:ℝ)*(C/n^(1/16:ℝ)) := by
  classical
  have hBig := staticActual_allRoot_component_numerics hInf P hP hMass (fun _ G=>actualStaticGoodGeometry G)
    (fun _ G hg=>of_decide_eq_true (Bool.and_eq_true_iff.mp hg).1)
    (fun i G hg=>by
      have hh := (Bool.and_eq_true_iff.mp hg).2
      have hi : actualAnyRootLongPath (logForestCut (Fintype.card (W i)) + 1) G=false ∧ actualAnyRootLargeSus G=false := by
        simpa only [Bool.not_eq_true',Bool.or_eq_false_iff] using hh
      exact hi.1)
  filter_upwards [actualStatic_bounded_geometry_eventually hInf P hP hMass,hBig,hCycle,
    hInf.eventually_ge_atTop (20000:ℝ)] with i hGeom hBig hCycle hN
  let n : ℝ := Fintype.card (W i)
  have hn : 0<n := by linarith
  have hd := (staticGlobalDegreeCap_bounds n hN).1
  have hd' : 0<(staticGlobalDegreeCap n:ℝ) := by exact_mod_cast hd
  have hShort := trueOrdinaryShortCycle_bad_budget (P i) (hP i) (Finset.Icc 3 (2*L+2))
    (fun j hj=>by have := (Finset.mem_Icc.mp hj).1; omega) (n^(1/16:ℝ)) (staticGlobalDegreeCap n) C
    (by positivity) hd' hC hCycle
  exact (actualStaticFullKeep_mass_loss L (P i) (hP i)).trans
    (add_le_add (add_le_add_right (add_le_add hGeom hBig) _) hShort)

end JSP960.BookPrivateCavity.SameM

