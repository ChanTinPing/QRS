module

public import CriticalQueryTrueResidualForestActualCubicRoot
public import CriticalQueryTrueResidualWholeSampleCut
public import CriticalQueryTrueResidualForestSliceRootBudget
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem forest_slice_map_population (e : X↪Y) (S : Finset X) (k : ℕ) (f : Finset Y→ℝ) :
    sliceMean (S.map e) k f=sliceMean S k (fun T=>f (T.map e)) := by
  unfold sliceMean
  rw [powersetCard_map,card_map,sum_map]
  rfl

omit [Fintype X] in
theorem forest_rooted_component_card_map (G : SimpleGraph Y) (e : X↪Y)
    (T : Finset X) (v : X) (hv : v∈T) :
    (rootedSampleComponent G (T.map e) (e v)).card=
      (rootedSampleComponent (G.comap e) T v).card := by
  let x : T := ⟨v,hv⟩
  let f : T→Y := e ∘ Subtype.val
  let g : T→X := Subtype.val
  have hf : Function.Injective f := e.injective.comp Subtype.val_injective
  have hg : Function.Injective g := Subtype.val_injective
  have h₁ := forest_label_root_size G f hf x
  have h₂ := forest_label_root_size (G.comap e) g hg x
  have hF : (univ : Finset ↥T).image f=T.map e := by
    ext y
    simp only [mem_image,mem_map,mem_univ,true_and]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  have hG : (univ : Finset ↥T).image g=T := by ext y; simp [g]
  rw [hF] at h₁
  rw [hG] at h₂
  exact h₁.symm.trans h₂

omit [Fintype X] in
theorem forest_slice_component_size_transport (G : SimpleGraph Y) (e : X↪Y)
    (U : Finset X) (k : ℕ) (Q : ℕ→ℝ) :
    sliceMean (U.map e) k (fun S=>∑ v∈S,Q (rootedSampleComponent G S v).card)=
      sliceMean U k (fun S=>∑ v∈S,Q (rootedSampleComponent (G.comap e) S v).card) := by
  rw [forest_slice_map_population]
  apply congrArg (sliceMean U k)
  funext S
  rw [sum_map]
  exact sum_congr rfl (fun v hv=>congrArg Q (forest_rooted_component_card_map G e S v hv))

omit [Fintype X] in
theorem forest_slice_largest_component_transport (G : SimpleGraph Y) (e : X↪Y)
    (U : Finset X) (k N : ℕ) :
    sliceMean (U.map e) k (fun S=>if ∃ v∈S,N≤(rootedSampleComponent G S v).card then (1:ℝ) else 0)=
      sliceMean U k (fun S=>if ∃ v∈S,N≤(rootedSampleComponent (G.comap e) S v).card then (1:ℝ) else 0) := by
  rw [forest_slice_map_population]
  apply congrArg (sliceMean U k)
  funext S
  have h : (∃ v∈S.map e,N≤(rootedSampleComponent G (S.map e) v).card) ↔
      ∃ v∈S,N≤(rootedSampleComponent (G.comap e) S v).card := by
    constructor
    · rintro ⟨y,hy,hh⟩
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact ⟨x,hx,(forest_rooted_component_card_map G e S x hx) ▸ hh⟩
    · rintro ⟨x,hx,hh⟩
      exact ⟨e x,mem_map.mpr ⟨x,hx,rfl⟩,(forest_rooted_component_card_map G e S x hx).symm ▸ hh⟩
  by_cases h' : ∃ v∈S.map e,N≤(rootedSampleComponent G (S.map e) v).card
  · rw [ite_eq_left h',ite_eq_left (h.mp h')]
  · rw [ite_eq_right h',ite_eq_right (fun hh=>h' (h.mpr hh))]

#print axioms forest_slice_component_size_transport
#print axioms forest_slice_largest_component_transport
end
end JSP960.CriticalQuery.FixedSample
