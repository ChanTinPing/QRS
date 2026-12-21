module

public import CriticalQueryTrueResidualForestNativeCorePlantedClosedDecoder
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem forest_placed_ordinal_readout {V : Type*} [DecidableEq V] {r k : ℕ}
    (E : Finset (Fin k×Fin k)) (f : Fin k→V) (g : Fin r→V)
    (hg : Function.Injective g) (e : Fin k↪Fin r) (he : ∀ i,g (e i)=f i) :
    readEnumerationPairs g (E.image (Prod.map f f))=forestPlaceOrdinalPairs E e := by
  have heq : (forestPlaceOrdinalPairs E e).image (Prod.map g g)=E.image (Prod.map f f) := by
    unfold forestPlaceOrdinalPairs
    rw [image_image]
    exact image_congr (fun ij _=>Prod.ext (he ij.1) (he ij.2))
  rw [←heq]
  exact read_enumeration_exact_pullback _ _ hg

theorem forest_clean_labelled_kernel_of_enumerated_core
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S H : Finset V) (r k : ℕ) (d : V) (hS : S.card=r) (hHS : H⊆S)
    (f : Fin k→V) (hf : Function.Injective f) (hF : ∀ i,f i∈H)
    (E : Finset (Fin k×Fin k))
    (hE : E.image (Prod.map f f)=literalInducedPairs G H)
    [Fintype (Fin k↪Fin r)] [Nonempty (Fin k↪Fin r)] :
    uniformlyRelabelPairs (readEnumerationPairs (Subtype.val ∘ nativeSampleEquiv S d r hS)
      (literalInducedPairs G H))=
      mapLaw (uniformFinite (Fin k↪Fin r)) (forestPlaceOrdinalPairs E) := by
  let σ := nativeSampleEquiv S d r hS
  let g : Fin r→V := Subtype.val ∘ σ
  let e : Fin k↪Fin r :=
    ⟨fun i=>σ.symm ⟨f i,hHS (hF i)⟩,
      fun i j h=>hf (congrArg Subtype.val (σ.symm.injective h))⟩
  have hEmb (i : Fin k) : g (e i)=f i := by
    change (σ (σ.symm (⟨f i,hHS (hF i)⟩ : S))).val=f i
    rw [σ.apply_symm_apply]
  rw [←hE,forest_placed_ordinal_readout E f g (Subtype.val_injective.comp σ.injective) e hEmb]
  exact forest_uniform_label_decoration_placement E e

#print axioms forest_clean_labelled_kernel_of_enumerated_core
end
end JSP960.CriticalQuery.FixedSample
