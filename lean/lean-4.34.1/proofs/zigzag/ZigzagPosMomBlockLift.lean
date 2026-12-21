module

public import ZigzagPosMomExchange
@[expose] public section

/-! Lifting a residual partition and all of its placements. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

def liftBlocks (h : V.card = x) (P : Finset (Block x)) :=
  P.image (fun D => D.map (vertex h).toEmbedding)

theorem map_biUnion {A B C : Type} [DecidableEq B] [DecidableEq C]
    (s : Finset A) (f : A → Finset B) (e : B ↪ C) :
    (s.biUnion f).map e = s.biUnion (fun i => (f i).map e) := by
  simp only [map_eq_image,biUnion_image]

theorem lift_internal (h : V.card = x) (P : Finset (Block x)) :
    internal (liftBlocks h P) = (internal P).map (edge h) := by
  rw [internal,internal,liftBlocks,image_biUnion,map_biUnion]
  simp only [Shadow.inner]

theorem lift_parts (h : V.card = x) (p : P ∈ parts univ b k) :
    liftBlocks h P ∈ parts V b k := by
  obtain ⟨hp,hc,hu,hd⟩ := mem_filter.mp p
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_,?_⟩
  · intro A hA
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hA
    have size := (mem_filter.mp (mem_powerset.mp hp hD)).2
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,by rwa [card_map]⟩
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact vertex_mem h j
  · rw [liftBlocks,card_image_of_injective _ (Finset.map_injective _),hc]
  · refine Eq.trans ?_ (vertices h)
    rw [liftBlocks,image_biUnion,← hu,map_biUnion];rfl
  intro A ha B hb ne
  obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hb
  exact (Finset.disjoint_map _).mpr (hd D hD U hU (fun eq => ne (by rw [eq])))

def vertexEquiv (h : V.card = x) : (univ : Block x) ≃ V :=
  Equiv.ofBijective (fun i => ⟨vertex h i.val,vertex_mem h _⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => Subtype.ext ((vertex h).injective (congrArg Subtype.val e)),
       by rw [Fintype.card_coe,Fintype.card_coe,card_univ,Fintype.card_fin,h]⟩)

def permBridge (h : V.card = x) : Perm x ≃ Equiv.Perm V :=
  Equiv.permCongr (vertexEquiv h)

theorem lift_rename (h : V.card = x) (σ : Perm x) (P : Finset (Block x)) :
    liftBlocks h (rename σ.symm P) =
      rename (permBridge h σ).symm (liftBlocks h P) := by
  unfold liftBlocks rename
  rw [image_image,image_image]
  refine image_congr fun D _ => ?_
  simp only [Function.comp_def,map_eq_image,image_image]
  refine image_congr fun i _ => ?_
  change vertex h (move σ.symm i) = move (permBridge h σ).symm (vertex h i)
  rw [on_set σ.symm (mem_univ i),on_set _ (vertex_mem h i)]
  let e := vertexEquiv h
  let j : (univ : Block x) := ⟨i,mem_univ _⟩
  change (e (σ.symm j)).val = (e (σ.symm (e.symm (e j)))).val
  rw [Equiv.symm_apply_apply]

theorem full_parts {g : ℕ} (p : Witness.Shape P b g) (hu : Witness.points P = x)
    (small : g < b) : P ∈ parts univ (b+1) P.card := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,rfl,?_,fun _ ha _ hb => p.dis ha hb⟩
  · intro D hd
    have a := p.gap D hd
    have c := p.cap D hd
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),mem_Ico.mpr (by omega)⟩
  refine eq_of_subset_of_card_le (subset_univ _) ?_
  rw [card_univ,Fintype.card_fin,card_biUnion p.dis]
  exact hu.ge

#print axioms full_parts
#print axioms lift_parts
#print axioms lift_rename

end CountGate

end Response.Zigzag.Replica.FibreRepair
