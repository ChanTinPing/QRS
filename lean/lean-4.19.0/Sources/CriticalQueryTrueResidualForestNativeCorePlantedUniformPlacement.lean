module

public import CriticalQueryActualLateNativeHoleUniformInjection
public import CriticalQueryTrueResidualForestNativeCorePlantedOrdinalDecoder
@[expose] public section

/-! Uniform labels on the whole original sample imply uniform injective
positions of the cyclic decorations, even if those decorations were
selected as an arbitrary function of the unlabelled sampled graph. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem forest_fin_embeddings_are_permutation_equivalent {r k : ℕ}
    (f g : Fin k↪Fin r) : ∃ σ : Equiv.Perm (Fin r), ∀ i,σ (f i)=g i := by
  induction k with
  | zero => exact ⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
  | succ k ih =>
    let f' : Fin k↪Fin r := (Fin.castSuccEmb : Fin k↪Fin (k+1)).trans f
    let g' : Fin k↪Fin r := (Fin.castSuccEmb : Fin k↪Fin (k+1)).trans g
    obtain ⟨σ,hσ⟩ := ih f' g'
    let x := σ (f (Fin.last k))
    let y := g (Fin.last k)
    let τ := Equiv.swap x y
    refine ⟨σ.trans τ,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact Equiv.swap_apply_left _ _
    · have he : σ (f j.castSucc)=g j.castSucc := hσ j
      change τ (σ (f j.castSucc))=g j.castSucc
      rw [he]
      have hj : j.castSucc≠Fin.last k := by
        intro h
        have h' := congrArg Fin.val h
        have hk := j.isLt
        change j.val=k at h'
        omega
      have h1 : g j.castSucc≠x := by
        intro hh
        exact hj (f.injective (σ.injective (he.trans hh)))
      have h2 : g j.castSucc≠y := fun hh=>hj (g.injective hh)
      exact Equiv.swap_apply_of_ne_of_ne h1 h2

theorem forest_uniform_perm_subplacement {r k : ℕ} (e : Fin k↪Fin r)
    [Fintype (Fin k↪Fin r)] [Nonempty (Fin k↪Fin r)] :
    mapLaw (uniformFinite (Equiv.Perm (Fin r)))
      (fun σ=>e.trans σ.toEmbedding)=uniformFinite (Fin k↪Fin r) := by
  classical
  apply uniform_map_from_fibre_permutations
  intro a b
  obtain ⟨τ,hτ⟩:=forest_fin_embeddings_are_permutation_equivalent a b
  let ρ : Equiv.Perm (Equiv.Perm (Fin r)) :=
    ⟨fun σ=>σ.trans τ,fun σ=>σ.trans τ.symm,
      fun σ=>Equiv.ext (fun i=>by change τ.symm (τ (σ i))=σ i; exact τ.symm_apply_apply _),
      fun σ=>Equiv.ext (fun i=>by change τ (τ.symm (σ i))=σ i; exact τ.apply_symm_apply _)⟩
  refine ⟨ρ,fun σ=>?_⟩
  constructor
  · intro h
    apply Function.Embedding.ext
    intro i
    apply τ.injective
    have hh := congrArg (fun a : Fin k↪Fin r=>a i) h
    change τ (σ (e i))=b i at hh
    exact hh.trans (hτ i).symm
  · intro h
    apply Function.Embedding.ext
    intro i
    have hh := congrArg (fun a : Fin k↪Fin r=>a i) h
    change τ (σ (e i))=b i
    exact (congrArg τ hh).trans (hτ i)

def forestPlaceOrdinalPairs {r k : ℕ} (E : Finset (Fin k×Fin k)) (e : Fin k↪Fin r) :
    Finset (Fin r×Fin r) :=
  E.image (Prod.map e e)

theorem forest_uniform_label_decoration_placement {r k : ℕ} (E : Finset (Fin k×Fin k))
    (e : Fin k↪Fin r) [Fintype (Fin k↪Fin r)] [Nonempty (Fin k↪Fin r)] :
    uniformlyRelabelPairs (forestPlaceOrdinalPairs E e)=
      mapLaw (uniformFinite (Fin k↪Fin r)) (forestPlaceOrdinalPairs E) := by
  unfold uniformlyRelabelPairs
  rw [←forest_uniform_perm_subplacement e,map_comp_law]
  congr 1
  funext σ
  unfold forestPlaceOrdinalPairs
  simp only [Function.comp_apply]
  rw [image_image]
  rfl

#print axioms forest_uniform_perm_subplacement
#print axioms forest_uniform_label_decoration_placement
end
end JSP960.CriticalQuery.FixedSample
