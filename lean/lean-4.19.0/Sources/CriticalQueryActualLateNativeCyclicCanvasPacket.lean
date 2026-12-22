module

public import CriticalQueryActualLateNativeCyclicCanvasBridge
public import CriticalQueryActualLateNativeReferenceCyclicConditionalKernel
@[expose] public section

/-! Removing bad packets costs their ordinary Poisson probability once.
The good packet type is exactly what the next finite staged theorem
needs: all its coordinates have a legal fixed-size planted slice. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativePacketSeed (w : ForestCorePacket V) : Finset V :=
  (forestCorePacketNonzero w).biUnion id

set_option maxHeartbeats 2800000 in
theorem native_labelled_planted_key_vs_legal_packet_canvas
    (G : SimpleGraph V) [DecidableRel G.Adj] (r n : ℕ) (hr : r≤Fintype.card V) (d : V)
    (a : Finset V→ℝ) (ha : ∀ C,0≤a C)
    (good : ForestCorePacket V→Prop) [DecidablePred good]
    (hg : ∀ w,good w→(nativePacketSeed w).card≤r)
    (hP : 0<eventProb (piLaw (fun C=>window (a C) (ha C) 2)) good) :
    let P := piLaw (fun C=>window (a C) (ha C) 2)
    let Q := nativeConditionalFiniteLaw P good hP
    let Ω := {w : ForestCorePacket V // good w}
    let k := fun ω : Ω=>r-(nativePacketSeed ω.val).card
    let K := fun ω : Ω=>nativePacketSeed ω.val
    let hk : ∀ ω,k ω≤((univ : Finset V)\K ω).card := fun ω=>by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      exact Nat.sub_le_sub_right hr _
    let P₀ : FiniteLaw Ω := {
      mass := fun ω=>Q.mass ω.val
      nonneg := fun ω=>Q.nonneg ω.val
      total := by
        have hU : (univ : Finset Ω)=(univ : Finset (ForestCorePacket V)).subtype good := by
          ext x
          simp
        change (∑ ω : Ω,Q.mass ω.val)=1
        rw [hU,Finset.sum_subtype_eq_sum_filter,Finset.sum_filter,←Q.total]
        apply sum_congr rfl
        intro w _
        by_cases hw : good w
        · rw [ite_eq_left hw]
        · rw [ite_eq_right hw]
          change 0=(nativeConditionalFiniteLaw P good hP).mass w
          rw [native_conditional_mass_at,ite_eq_right hw] }
    let target := applyFiniteRandomKernel P₀ (fun ω=>applyFiniteRandomKernel
      (retainedSliceLaw (univ\K ω) (k ω) (hk ω))
      (fun X=>mapLaw (forestPlantedPhysicalCanvasKernel G (K ω) X (k ω) n r (hk ω) d) nativeCyclicKeyOfCanvas))
    halfMassL1 (applyFiniteRandomKernel (forestCorePlantedDecoratedTapeLaw G a ha r hr n)
      (nativeCyclicTapeKeyPlacement G r hr d n)) target≤eventProb P (fun w=>¬good w) := by
  classical
  intro P Q Ω k K hk P₀ target
  let J := fun w =>applyFiniteRandomKernel (pathLaw
    (trueComponentKernel G (forestCorePacketCursor r hr w)) [] n)
    (fun tape=>nativeCyclicTapeKeyPlacement G r hr d n (w,tape))
  have hRepack : applyFiniteRandomKernel (forestCorePlantedDecoratedTapeLaw G a ha r hr n)
      (nativeCyclicTapeKeyPlacement G r hr d n)=applyFiniteRandomKernel P J := by
    exact forest_apply_finite_kernel_join P _ _
  have hLift : mapLaw P₀ Subtype.val=Q := by
    apply eqLaw_of_mass
    funext w
    simp only [native_finite_key_mass]
    by_cases hg' : good w
    · rw [show (fun z : Ω=>z.val=w)=(fun z : Ω=>z=⟨w,hg'⟩) from
         funext fun z=>propext ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩]
      rw [native_eventProb_atom_mass]
    · have ht : (fun z : Ω=>z.val=w)=(fun _=>False) := by
        funext z
        exact propext (iff_false_intro (fun h=>hg' (h ▸ z.property)))
      rw [ht]
      unfold Q
      rw [native_conditional_mass_at,ite_eq_right hg']
      simp [eventProb]
  have hTarget : applyFiniteRandomKernel Q J=target := by
    rw [←hLift,forest_apply_kernel_map_input]
    apply congrArg (applyFiniteRandomKernel P₀)
    funext ω
    have hT : forestCorePacketCursor r hr ω.val=forestPlantedCursor (K ω) (k ω) (hk ω) := rfl
    dsimp only [Function.comp_apply,J]
    rw [←forest_planted_eager_full_law,forest_apply_kernel_map_input]
    have hU : (forestCorePacketCursor r hr ω.val).state.unseen=univ\K ω := by
      rw [hT]
      change univ\(K ω).toList.toFinset=univ\K ω
      simp
    have hK : (forestCorePacketCursor r hr ω.val).quota=k ω := rfl
    have hSlice : retainedSliceLaw (forestCorePacketCursor r hr ω.val).state.unseen
      (forestCorePacketCursor r hr ω.val).quota (forestCorePacketCursor r hr ω.val).valid=
      retainedSliceLaw (univ\K ω) (k ω) (hk ω) := by
      apply eqLaw_of_mass
      funext X
      simp only [retainedSliceLaw,hU,hK]
    rw [hSlice]
    have hSupport (X : Finset V) (hh : 0<(retainedSliceLaw (univ\K ω) (k ω) (hk ω)).mass X) :
        X∈((univ : Finset V)\K ω).powersetCard (k ω) := by
      by_cases h : X∈((univ : Finset V)\K ω).powersetCard (k ω)
      · exact h
      · have hz : (retainedSliceLaw (univ\K ω) (k ω) (hk ω)).mass X=0 := ite_eq_right h
        linarith
    have hAg : ∀ X,0<(retainedSliceLaw (univ\K ω) (k ω) (hk ω)).mass X →
        (nativeCyclicTapeKeyPlacement G r hr d n
          (ω.val,forestPlantedEagerTape G (forestCorePacketCursor r hr ω.val)
            ((K ω)∪X) n))=
          mapLaw (forestPlantedPhysicalCanvasKernel G (K ω) X (k ω) n r (hk ω) d) nativeCyclicKeyOfCanvas := by
      intro X hX
      apply native_cyclic_tape_placement_equals_physical_canvas G r n hr d ω.val X (hg _ ω.property)
      exact hSupport X hX
    apply finite_law_eq_of_path_means
    intro u
    rw [forest_path_mean_apply_finite_kernel,forest_path_mean_apply_finite_kernel]
    unfold pathMean
    apply sum_congr rfl
    intro X _
    by_cases hX : 0<(retainedSliceLaw (univ\K ω) (k ω) (hk ω)).mass X
    · have hMem := hSupport X hX
      have hAgree : X∩(forestCorePacketCursor r hr ω.val).state.unseen=
          (K ω∪X)∩(forestCorePacketCursor r hr ω.val).state.unseen := by
        rw [hU]
        ext x
        have hSub := (mem_powersetCard.mp hMem).1
        have hx (hh : x∈X) : x∉K ω := (mem_sdiff.mp (hSub hh)).2
        by_cases h : x∈X <;> simp [h,hx]
      dsimp only [Function.comp_apply]
      rw [forest_planted_eager_unseen G _ _ _ hAgree n,hAg X hX]
    · rw [le_antisymm (le_of_not_gt hX) ((retainedSliceLaw (univ\K ω) (k ω) (hk ω)).nonneg X)]
      simp only [zero_mul]
  rw [hRepack,←hTarget,←native_conditioning_half_l1_exact P good hP]
  exact mass_l1_common_random_kernel_contracts P Q J

#print axioms native_labelled_planted_key_vs_legal_packet_canvas
end
end JSP960.CriticalQuery.FixedSample

