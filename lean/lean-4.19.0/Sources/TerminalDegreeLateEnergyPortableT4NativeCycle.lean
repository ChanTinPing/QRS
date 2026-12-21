module

public import BookPrivateCavitySameMStaticPositiveT4NativeCycle
public import TerminalDegreeLateEnergyPortableT4NativeQuery
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly JSP960.CriticalQuery.FixedSample
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw Reservoir
open scoped BigOperators Topology Classical
noncomputable section


set_option maxHeartbeats 2200000
theorem t4_actual_carrier_cycles_fixed_cap_portable
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (K : ℕ)  :
    ∀ᶠ i in atTop,∀ j∈Icc 3 K,∀ f : Fin j↪(W i⊕Bool),
      weightedTest (actualPhysicalStaticMass (W i)) (fun G=>closedCycleInjectionB (fullNeighbors G.1) f)≤
        2*((staticGlobalDegreeCap (Fintype.card (W i)):ℝ)/(Fintype.card (W i⊕Bool):ℝ))^j := by
  have hN : Tendsto (fun i=>Fintype.card (W i)+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp hInf
  filter_upwards [hN.eventually (t4_fixed_bound_host_upper_portable K 1 (by norm_num)),
    hInf.eventually_ge_atTop (40000:ℕ)] with i hF hi
  intro j hj f
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
  have h := t4_native_cycle_query_exact hlo f
  rw [h]
  let φ := f.trans (staticCarrierRelabel (W i)).toEmbedding
  let E := t4WalkSupport φ (cycleSuccessor j)
  have hM : E.card=j := t4_cycle_support_card hlo φ
  have hC := t4WalkSupport_complete φ (cycleSuccessor j)
    (fun k h=> t4_cycle_successor_ne hlo k (φ.injective h))
  have hUp := hF E (hM.symm ▸ (show 2≤j by omega)) (hM.symm ▸ hhi) hC
  rw [hM] at hUp
  refine hUp.trans ?_
  norm_num
  apply pow_le_pow_left₀ (by unfold t4Nominal; positivity)
  exact t4_nominal_le_static_cap hi

end
end JSP960.BookPrivateCavity.SameM
