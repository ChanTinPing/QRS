module

public import CriticalQueryActualLateNativeCyclicForestRefinement
@[expose] public section

/-! Coarse-to-frozen conditional forest TV, with the literal label mask.
The random conditional graph is not compared to an independent sample
of physical positions. Its physical pins are forgotten only after the
fibre-wise estimate, paid under the same uniform sample. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_positive_key_read_agree {X K A : Type*} [Fintype X] [DecidableEq K]
    [Fintype A] [DecidableEq A]
    (P : FiniteLaw X) (key : X→K) (k : K) (f g : X→A)
    (hP : 0<eventProb P (fun x=>key x=k)) (h : ∀ x,key x=k→f x=g x) :
    mapLaw (nativeFiniteKeyFibre P key k) f=mapLaw (nativeFiniteKeyFibre P key k) g := by
  classical
  unfold nativeFiniteKeyFibre
  rw [dite_eq_left hP]
  apply finite_law_eq_of_path_means
  intro u
  rw [pathMean_mapLaw,pathMean_mapLaw]
  apply mul_left_cancel₀ hP.ne'
  rw [native_conditional_mean_scaled,native_conditional_mean_scaled]
  apply congrArg (pathMean P)
  funext x
  by_cases hx : key x=k
  · simp only [ite_eq_left hx,Function.comp_apply,h x hx]
  · simp only [ite_eq_right hx]

def nativeForestPositionsEncode (r : ℕ) (C : NativeLabelledCycleBlock r)
    (F : Finset (nativeForestPositions r C×nativeForestPositions r C)) :
    Finset (Fin r×Fin r) :=
  F.image (Prod.map Subtype.val Subtype.val)

theorem nativeForestPositionsEncode_injective (r : ℕ) (C : NativeLabelledCycleBlock r) :
    Function.Injective (nativeForestPositionsEncode r C) := by
  unfold nativeForestPositionsEncode
  exact image_injective (fun a b h=>Prod.ext
    (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2500000 in
theorem native_cyclic_forest_tv_average_from_fine
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (hr : r≤U.card) (d : V)
    (K : Finset ℕ) [Fintype (Fin r↪↥U)] [Nonempty (Fin r↪↥U)]
    (ref : (C : NativeLabelledCycleBlock r)→FiniteLaw
      (Finset (nativeForestPositions r C×nativeForestPositions r C)))
    (err : NativeCyclicFineKey V r→ℝ)
    (hF : ∀ (e₀ : Fin r↪↥U), (nativeCyclicFineInjectionKey G U r K e₀).2.2=true →
      let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
      let Y := ForestPhysicalRetained (V:=nativeForestPositions r C)
        (nativeCyclicFrozenResidue G U r K e₀) G (fun A=>A.IsAcyclic)
      ∀ [Fintype Y] [Nonempty Y],
      halfMassL1 (mapLaw (uniformFinite Y) (fun v=>forestCanonicalDirected
        (forestCanonicalRetainedDecode (nativeCyclicFrozenResidue G U r K e₀) G v))) (ref C) ≤
        err (nativeCyclicFineInjectionKey G U r K e₀)) :
    let P := nativeHostHoleLabelledLaw G U r hr d
    let key := nativeLabelledCycleKey r K
    let fine := nativeCyclicFineInjectionKey G U r K
    pathMean (mapLaw P key) (fun C=>
      halfMassL1 (mapLaw (nativeFiniteKeyFibre P key C) (nativeMaskedForestRead r C)) (ref C))≤
    pathMean (uniformFinite (Fin r↪↥U)) (fun e=>if (fine e).2.2=true then err (fine e) else 1) := by
  classical
  intro P key fine
  let I := uniformFinite (Fin r↪↥U)
  let f := nativeInjectionPairs G U r
  have hP : P=mapLaw I f := native_labelled_hole_is_uniform_injection G U r hr d
  let encode := nativeForestPositionsEncode r
  let J := fun C=>mapLaw (ref C) (encode C)
  let g := fun e=>encode (key (f e)) (nativeMaskedForestRead r (key (f e)) (f e))
  let c := fun z : NativeCyclicFineKey V r=>z.1
  let good := fun z : NativeCyclicFineKey V r=>z.2.2=true
  have hcoarse : c ∘ fine=key ∘ f := rfl
  have hRoot : ∀ C,0<(mapLaw I (c ∘ fine)).mass C →
      halfMassL1 (mapLaw (nativeFiniteKeyFibre I (c ∘ fine) C) g) (J C)=
      halfMassL1 (mapLaw (nativeFiniteKeyFibre P key C) (nativeMaskedForestRead r C)) (ref C) := by
    intro C hC
    have hp : 0<eventProb I (fun e=>(c ∘ fine) e=C) :=
      (native_finite_key_mass I _ C) ▸ hC
    have hG := native_positive_key_read_agree I (c ∘ fine) C g
      (fun e=>encode C (nativeMaskedForestRead r C (f e))) hp (fun e h=>by
        have h' : key (f e)=C := h
        unfold g
        rw [h'])
    rw [hG,hcoarse,hP,native_conditional_fibre_mapLaw]
    let A := nativeFiniteKeyFibre I (key ∘ f) C
    have hM : mapLaw A (fun e=>encode C (nativeMaskedForestRead r C (f e)))=
        mapLaw (mapLaw (mapLaw A f) (nativeMaskedForestRead r C)) (encode C) := by
      rw [map_comp_law,map_comp_law]
      rfl
    change halfMassL1 (mapLaw A (fun e=>encode C (nativeMaskedForestRead r C (f e)))) (J C)=
      halfMassL1 (mapLaw (mapLaw A f) (nativeMaskedForestRead r C)) (ref C)
    rw [hM]
    exact native_half_l1_mapLaw_injection _ _ _ (nativeForestPositionsEncode_injective r C)
  have hpMap : mapLaw P key=mapLaw I (c ∘ fine) := by rw [hcoarse,hP,map_comp_law]
  rw [hpMap]
  have hMean :
      pathMean (mapLaw I (c ∘ fine)) (fun C=>
        halfMassL1 (mapLaw (nativeFiniteKeyFibre P key C) (nativeMaskedForestRead r C)) (ref C))=
      pathMean (mapLaw I (c ∘ fine)) (fun C=>
        halfMassL1 (mapLaw (nativeFiniteKeyFibre I (c ∘ fine) C) g) (J C)) := by
    unfold pathMean
    apply sum_congr rfl
    intro C _
    dsimp only
    by_cases hp : 0<(mapLaw I (c ∘ fine)).mass C
    · rw [hRoot C hp]
    · rw [le_antisymm (le_of_not_gt hp) ((mapLaw I (c ∘ fine)).nonneg C),zero_mul,zero_mul]
  rw [hMean]
  have hTail : pathMean I (fun x=>@ite ℝ (good (fine x)) (Classical.propDecidable _) (err (fine x)) 1)=
      pathMean (uniformFinite (Fin r↪↥U)) (fun e=>if (fine e).2.2=true then err (fine e) else 1) := by
    apply congrArg (pathMean I)
    funext x
    by_cases h : (fine x).2.2=true <;> simp [good,h]
  rw [←hTail]
  refine native_conditional_tv_loose_bad_gates I fine c g J good err ?_
  intro z hz hg
  have hFind : ∃ e₀,fine e₀=z := by
    by_contra h
    have he : (mapLaw I fine).mass z=0 := by
      rw [native_finite_key_mass]
      unfold eventProb
      exact sum_eq_zero (fun e _=>ite_eq_right (fun h'=>h ⟨e,h'⟩))
    exact hz.ne' he
  obtain ⟨e₀,he⟩ := hFind
  rw [←he] at hg ⊢
  let C := key (f e₀)
  have hg' : (nativeCyclicFineInjectionKey G U r K e₀).2.2=true := hg
  have h0 := native_cyclic_good_fine_self G U r K e₀ hg'
  let Y := ForestPhysicalRetained (V:=nativeForestPositions r C)
    (nativeCyclicFrozenResidue G U r K e₀) G (fun A=>A.IsAcyclic)
  let : Fintype Y := Fintype.ofFinite Y
  let : Nonempty Y := ⟨nativeCyclicFrozenAcyclicEquiv G U r K e₀ ⟨e₀,h0⟩⟩
  have hq : 0<eventProb I (fun e=>fine e=fine e₀) :=
    eventProb_of_positive_atom _ _ _ rfl (by unfold I uniformFinite; positivity)
  have ht := native_positive_key_read_agree I fine (fine e₀) g
    (fun e=>encode C (nativeMaskedForestRead r C (f e))) hq (fun e ee=>by
      have h : key (f e)=C := congrArg Prod.fst ee
      unfold g
      rw [h])
  change halfMassL1 (mapLaw (nativeFiniteKeyFibre I fine (fine e₀)) g) (J C)≤_
  have hm : mapLaw (nativeFiniteKeyFibre I fine (fine e₀))
      (fun e=>encode C (nativeMaskedForestRead r C (f e)))=
      mapLaw (mapLaw (nativeFiniteKeyFibre I fine (fine e₀))
        (fun e=>nativeMaskedForestRead r C (f e))) (encode C) := by rw [map_comp_law]; rfl
  rw [ht,hm]
  unfold J
  apply (halfMassL1_mapLaw_contraction _ _ _).trans
  rw [native_cyclic_fine_read_uniform_frozen G U r K e₀ hg']
  exact hF e₀ hg'

#print axioms native_cyclic_forest_tv_average_from_fine
end
end JSP960.CriticalQuery.FixedSample

