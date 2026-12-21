module

public import CriticalQueryActualLateNativeCyclicPhysicalPerronGate
public import CriticalQueryActualLateNativeHoleUniformInjection
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2400000 in
theorem native_cyclic_labelled_hole_comap_univ
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (r : ℕ) (hr : r≤H.card) (d : H)
    [Fintype (Fin r↪↥H)] [Nonempty (Fin r↪↥H)] :
    let G₀ := G.comap (Subtype.val : ↥H→V)
    nativeHostHoleLabelledLaw G H r hr d.val=
      nativeHostHoleLabelledLaw G₀ univ r (by simpa only [card_univ,Fintype.card_coe] using hr) d := by
  classical
  intro G₀
  let U := (univ : Finset ↥H)
  let e : ↥H≃↥U := ⟨fun x=>⟨x,mem_univ _⟩,Subtype.val,fun _=>rfl,fun _=>Subtype.ext rfl⟩
  let m := (Equiv.refl (Fin r)).embeddingCongr e
  letI : Fintype (Fin r↪↥U) := Fintype.ofFinite _
  letI : Nonempty (Fin r↪↥U) := ⟨m (Classical.choice inferInstance)⟩
  have h1 := native_labelled_hole_is_uniform_injection G H r hr d.val
  have hK : r≤U.card := by simpa only [U,card_univ,Fintype.card_coe] using hr
  have h2 := native_labelled_hole_is_uniform_injection G₀ U r hK d
  change nativeHostHoleLabelledLaw G H r hr d.val=nativeHostHoleLabelledLaw G₀ U r hK d
  rw [h1,h2,←forest_uniform_law_through_equiv m,map_comp_law]
  apply congrArg (mapLaw (uniformFinite (Fin r↪↥H)))
  funext f
  ext ab
  change ab∈nativeInjectionPairs G H r f ↔ ab∈nativeInjectionPairs G₀ U r (m f)
  rw [native_injection_pair_mem_iff_adj,native_injection_pair_mem_iff_adj]
  rfl

omit [DecidableEq V] in
theorem native_cyclic_induced_degrees_codegrees_mono
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    let G₀ := G.comap (Subtype.val : ↥H→V)
    (∀ x : H,(neighbors G₀ x).card≤(neighbors G x.val).card) ∧
    (∀ x y : H,(hostHits G₀ x (neighbors G₀ y)).card≤
      (hostHits G x.val (neighbors G y.val)).card) := by
  classical
  intro G₀
  let e : ↥H↪V := ⟨Subtype.val,Subtype.val_injective⟩
  constructor
  · intro x
    rw [←card_map (f:=e)]
    apply card_le_card
    rintro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    simp only [neighbors,hostHits,mem_filter,mem_univ,true_and] at hy ⊢
    exact hy
  · intro x y
    rw [←card_map (f:=e)]
    apply card_le_card
    rintro z hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    simp only [neighbors,hostHits,mem_filter,mem_univ,true_and] at hw ⊢
    exact hw

omit [Fintype V] [DecidableEq V] in
theorem native_cyclic_induced_triangle_free
    (G : SimpleGraph V) (H : Finset V) (h : NoTriangle G) :
    NoTriangle (G.comap (Subtype.val : ↥H→V)) := by
  intro x y z hx hy hz
  exact h x.val y.val z.val hx hy hz

#print axioms native_cyclic_labelled_hole_comap_univ
#print axioms native_cyclic_induced_degrees_codegrees_mono
end
end JSP960.CriticalQuery.FixedSample

