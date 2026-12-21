module

public import BookPrivateCavitySameMStaticPositiveT4NativeQuery
public import BookPrivateCavitySameMStaticPositiveT4NativeMaxDegree
public import BookPrivateCavitySameMStaticPositiveT4Walk
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly JSP960.CriticalQuery.FixedSample
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw Reservoir
open scoped BigOperators Topology Classical
noncomputable section

theorem t4_cycle_successor_val {j : ℕ} (i : Fin j) :
    (cycleSuccessor j i).val=if i.val+1<j then i.val+1 else 0 := by
  unfold cycleSuccessor
  split <;> rfl

theorem t4_cycle_successor_ne {j : ℕ} (hj : 3≤j) (i : Fin j) :
    i≠cycleSuccessor j i := by
  intro h
  have he := congrArg Fin.val h
  rw [t4_cycle_successor_val] at he
  have hi := i.isLt
  split at he <;> omega

theorem t4_cycle_successor_twice_ne {j : ℕ} (hj : 3≤j) (i : Fin j) :
    cycleSuccessor j (cycleSuccessor j i)≠i := by
  intro h
  have he := congrArg Fin.val h
  rw [t4_cycle_successor_val,t4_cycle_successor_val] at he
  have hi := i.isLt
  by_cases hn : i.val+1<j
  · simp only [if_pos hn] at he
    split at he <;> omega
  · simp only [if_neg hn,zero_add,if_pos (show 1<j by omega)] at he
    omega

theorem t4_cycle_support_card {j n : ℕ} (hj : 3≤j) (f : Fin j↪Fin n) :
    (t4WalkSupport f (cycleSuccessor j)).card=j := by
  have hInj : Function.Injective (fun i=>canonicalEdge (f i).val (f (cycleSuccessor j i)).val) := by
    intro i k h
    change edge (f i).val (f (cycleSuccessor j i)).val =
      edge (f k).val (f (cycleSuccessor j k)).val at h
    rcases (t4_edge_eq_iff _ _ _ _).mp h with ⟨h1,_⟩|⟨h1,h2⟩
    · exact f.injective (Fin.ext h1)
    · have hA := f.injective (Fin.ext h1)
      have hB := f.injective (Fin.ext h2)
      exact False.elim (t4_cycle_successor_twice_ne hj i (by rw [hB,←hA]))
  unfold t4WalkSupport
  rw [card_image_of_injective _ hInj,card_univ,Fintype.card_fin]

theorem t4_native_cycle_query_exact {V : Type*} [Fintype V] [DecidableEq V]
    {j : ℕ} (hj : 3≤j) (f : Fin j↪(V⊕Bool)) :
    weightedTest (actualPhysicalStaticMass V) (fun G=>closedCycleInjectionB (fullNeighbors G.1) f) =
    t4OriginalPositive (Fintype.card V+2)
      (t4WalkSupport (f.trans (staticCarrierRelabel V).toEmbedding) (cycleSuccessor j)) := by
  classical
  let φ := f.trans (staticCarrierRelabel V).toEmbedding
  unfold actualPhysicalStaticMass actualStaticRankPush
  rw [weightedTest_pushforward_finite,t4_weightedTest_fullWeight]
  unfold t4OriginalPositive
  congr 1
  funext r
  apply Bool.eq_iff_iff.mpr
  let n := Fintype.card V+2
  let g := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  have hne (i : Fin j) : φ i≠φ (cycleSuccessor j i) :=
    fun h=>t4_cycle_successor_ne hj i (φ.injective h)
  rw [t4WalkSupport_hit_iff φ (cycleSuccessor j) hne]
  unfold closedCycleInjectionB closedCycleInjection
  simp only [decide_eq_true_eq,fullNeighbors,mem_filter,mem_univ,true_and]
  change (∀ i,finiteTerminalGraphBool (staticCarrierRelabel V) g (f i) (f (cycleSuccessor j i))=true) ↔ _
  constructor
  · intro h i
    have hh := h i
    unfold finiteTerminalGraphBool at hh
    simp only [show (staticCarrierRelabel V) (f i) ≠ (staticCarrierRelabel V) (f (cycleSuccessor j i))
      from hne i,if_false,decide_eq_true_eq] at hh
    exact ⟨hne i,hh⟩
  · intro h i
    unfold finiteTerminalGraphBool
    simp only [show (staticCarrierRelabel V) (f i) ≠ (staticCarrierRelabel V) (f (cycleSuccessor j i))
      from hne i,if_false,decide_eq_true_eq]
    exact (h i).2

theorem t4_nominal_le_static_cap {m : ℕ} (hm : 40000≤m) :
    t4Nominal (m+2)≤(staticGlobalDegreeCap (m:ℝ):ℝ)/((m:ℝ)+2) := by
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hm2 : (40000:ℝ)≤m := by exact_mod_cast hm
  have hD : (715/1000:ℝ)*Real.sqrt (m:ℝ)≤(staticGlobalDegreeCap (m:ℝ):ℝ) := by
    have hs : (200:ℝ)≤Real.sqrt (m:ℝ) := by
      have h := Real.sqrt_le_sqrt hm2
      norm_num at h
      exact h
    have hf := Nat.lt_floor_add_one ((18/25:ℝ)*Real.sqrt (m:ℝ))
    unfold staticGlobalDegreeCap
    linarith only [hs,hf]
  have hS : Real.sqrt (((m:ℝ)+2)/2)≤(715/1000:ℝ)*Real.sqrt (m:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hm0.le]
    linarith only [hm2]
  apply (le_div_iff₀ (by positivity : 0<(m:ℝ)+2)).mpr
  refine le_trans ?_ (hS.trans hD)
  unfold t4Nominal
  push_cast
  rw [Real.sqrt_div (by positivity : 0≤(m:ℝ)+2),Real.sqrt_mul (by norm_num : 0≤(2:ℝ)),mul_comm ((Real.sqrt 2 * Real.sqrt ((m:ℝ)+2))⁻¹),←div_eq_mul_inv]
  have hs := Real.sqrt_pos.mpr (show 0<(m:ℝ)+2 by positivity)
  have h2 := Real.sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)
  apply (div_le_div_iff₀ (mul_pos h2 hs) h2).mpr
  apply le_of_eq
  calc
    ((m:ℝ)+2)*Real.sqrt 2 = Real.sqrt 2*(Real.sqrt ((m:ℝ)+2))^2 := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    _ = Real.sqrt ((m:ℝ)+2)*(Real.sqrt 2*Real.sqrt ((m:ℝ)+2)) := by ring

theorem t4_actual_carrier_cycles_fixed_cap
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (K : ℕ) (hK : ((K:ℝ)+55)*sharedCutEta<1/2) :
    ∀ᶠ i in atTop,∀ j∈Icc 3 K,∀ f : Fin j↪(W i⊕Bool),
      weightedTest (actualPhysicalStaticMass (W i)) (fun G=>closedCycleInjectionB (fullNeighbors G.1) f)≤
        2*((staticGlobalDegreeCap (Fintype.card (W i)):ℝ)/(Fintype.card (W i⊕Bool):ℝ))^j := by
  have hN : Tendsto (fun i=>Fintype.card (W i)+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp hInf
  filter_upwards [hN.eventually (t4_fixed_bound_host_upper K hK 1 (by norm_num)),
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
