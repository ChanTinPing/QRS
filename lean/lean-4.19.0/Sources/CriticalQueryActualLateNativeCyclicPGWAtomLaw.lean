module

public import CriticalQueryActualLateNativeCyclicPGWAtomPlacement
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

theorem native_pgw_canvas_some_card {r W T L : ℕ}
    (u : Fin L→Option (Fin r)) (w : Path (Option (Fin (W+3))) T)
    (h : nativeCyclicCanonicalForestLegal r W T (nativeCyclicCanonicalSeedList u).sum w)
    (σ : Equiv.Perm (Fin r)) (C : NativeLabelledCycleBlock r)
    (hC : nativeCyclicCanvasOptionKey
      (forestPlantedCoreCanvasPerm (forestPlantedCoreCanvas r W T
      (nativeCyclicCanonicalSeedPairs 0 (nativeCyclicCanonicalSeedList u))
        (nativeCyclicCanonicalSeedList u).sum w) σ)=some C) :
    C.1.card=(forestPlantedOrdinalFromTape (nativeCyclicCanonicalSeedList u).sum W T w).known := by
  let ls := nativeCyclicCanonicalSeedList u
  let D := forestPlantedOrdinalFromTape ls.sum W T w
  have hR : D.known≤r := h.2.2.1
  obtain ⟨hP,hU⟩ := native_pgw_clean_frame_parent ls.sum W T w h.1
  have hRaw := native_pgw_finite_key_good r (nativePGWCatalog L) ls D hR
    (native_pgw_seed_lengths_exact u) hP hU
  let E := finiteOrdinalPairs r (nativePGWDecoratedNatPairs ls D)
  change nativeCyclicCanvasOptionKey (forestPlantedCoreCanvasPerm
    (if hr : D.known≤r then nativeCanvasLift hr (forestPlantedDecoratedOrdinalPairs
      (nativeCyclicCanonicalSeedPairs 0 ls) D) else none) σ)=_ at hC
  rw [dite_eq_left hR] at hC
  unfold nativeCanvasLift forestPlantedCoreCanvasPerm nativeCyclicCanvasOptionKey at hC
  rw [native_pgw_lift_decoration_exact r ls D hR hP] at hC
  have he : nativeCycleKeyFromPairs r (E.image (Prod.map σ σ))=C := Option.some.inj hC
  have hSize : (nativeCycleKeyFromPairs r E).1.card=D.known := hRaw.2
  exact (congrArg (fun K : NativeLabelledCycleBlock r=>K.1.card) he.symm).trans
    ((native_pgw_typed_good_relabel r (nativePGWCatalog L) E σ hRaw.1).2.trans hSize)

def nativePgwQualifiedPlacement {r W T L : ℕ} (u : Fin L→Option (Fin r))
    (C : NativeLabelledCycleBlock r) (w : Path (Option (Fin (W+3))) T)
    (e : Fin C.1.card↪Fin r) : Prop :=
  let ls := nativeCyclicCanonicalSeedList u
  let D := forestPlantedOrdinalFromTape ls.sum W T w
  nativeCyclicCanonicalForestLegal r W T ls.sum w ∧
    ∃ h : D.known=C.1.card,
    nativeCycleKeyFromPairs r (forestPlaceOrdinalPairs
      (forestPlantedDecoratedOrdinalPairs (nativeCyclicCanonicalSeedPairs 0 ls) D) ((finCongr h).toEmbedding.trans e))=C

set_option maxHeartbeats 8500000 in
theorem native_pgw_canonical_atom_labelled_path {r W T L : ℕ}
    (μ : ℝ) (hμ : 0≤μ) (u : Fin L→Option (Fin r))
    (hSeed : nativeCyclicCanonicalSeedLegal u T) (C : NativeLabelledCycleBlock r)
    [Fintype (Fin C.1.card↪Fin r)] [Nonempty (Fin C.1.card↪Fin r)] :
    let P := pathLaw (forestPlantedVisibleKernel (nativeCyclicCanonicalSeedList u).sum W μ hμ) [] T
    let Q := uniformFinite (Fin C.1.card↪Fin r)
    (nativeCyclicCanonicalPgwKernel r W T L μ hμ u).mass (some C)=
      eventProb (join P (fun _=>Q)) (fun z=>nativePgwQualifiedPlacement u C z.1 z.2) := by
  intro P Q
  unfold nativeCyclicCanonicalPgwKernel
  dsimp only
  rw [ite_eq_left hSeed,native_pgw_kernel_atom_mass]
  unfold eventProb
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  let ls := nativeCyclicCanonicalSeedList u
  let D := forestPlantedOrdinalFromTape ls.sum W T w
  have hS (f : Fin C.1.card↪Fin r) :
      nativePgwQualifiedPlacement u C w f ↔
      nativeCyclicCanonicalForestLegal r W T ls.sum w ∧
        ∃ h : D.known=C.1.card,nativeCycleKeyFromPairs r
          (forestPlaceOrdinalPairs (forestPlantedDecoratedOrdinalPairs (nativeCyclicCanonicalSeedPairs 0 ls) D)
            ((finCongr h).toEmbedding.trans f))=C := Iff.rfl
  have hFactor : (∑ e,if nativePgwQualifiedPlacement u C w e then P.mass w*Q.mass e else 0)=
      P.mass w*(∑ e,if nativePgwQualifiedPlacement u C w e then Q.mass e else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    by_cases h : nativePgwQualifiedPlacement u C w e <;> simp [h]
  simp only [join]
  rw [hFactor]
  apply congrArg (fun z=>P.mass w*z)
  by_cases hw : nativeCyclicCanonicalForestLegal r W T ls.sum w
  · rw [ite_eq_left hw]
    by_cases hk : D.known=C.1.card
    · let m := (finCongr hk).embeddingCongr (Equiv.refl (Fin r))
      let : Fintype (Fin D.known↪Fin r) := Fintype.ofFinite _
      let : Nonempty (Fin D.known↪Fin r) := ⟨m.symm (Classical.choice inferInstance)⟩
      have h := native_pgw_canvas_to_prefix_injection r W T ls w hw.2.2.1
      dsimp only at h
      rw [h,←forest_uniform_law_through_equiv m.symm,map_comp_law,forest_planted_map_mass_event]
      unfold eventProb
      apply sum_congr rfl
      intro e _
      have hh : ((m.symm e) : Fin D.known↪Fin r)=((finCongr hk).toEmbedding.trans e) := by ext; rfl
      simp only [Function.comp_apply,hh,Option.some.injEq,(hS e),hw,true_and]
      exact if_congr ⟨fun h=>⟨hk,h⟩,by rintro ⟨he,h⟩; exact h⟩ rfl rfl
    · have hNo (e : Fin C.1.card↪Fin r) : ¬nativePgwQualifiedPlacement u C w e :=
        fun hn=>hk ((hS e).mp hn).2.choose
      simp only [hNo,ite_false,sum_const_zero]
      unfold forestPlantedCoreCanvasRelabel
      rw [map_comp_law,forest_planted_map_mass_event]
      unfold eventProb
      apply sum_eq_zero
      intro σ _
      simp only [Function.comp_apply]
      rw [ite_eq_right (fun h=>hk (native_pgw_canvas_some_card u w hw σ C h).symm)]
  · rw [ite_eq_right hw]
    have hNo (e : Fin C.1.card↪Fin r) : ¬nativePgwQualifiedPlacement u C w e :=
      fun hn=>hw ((hS e).mp hn).1
    simp [hNo,dummy]

#print axioms native_pgw_canonical_atom_labelled_path
end
end JSP960.CriticalQuery.FixedSample

