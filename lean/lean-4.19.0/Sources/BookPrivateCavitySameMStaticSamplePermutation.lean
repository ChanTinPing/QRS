module

public import BookPrivateCavitySameMStaticSampleVariance
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {L V : Type*} [Fintype V]

def permImageEmbedding (e : Equiv.Perm V) (f : L↪V) : L↪V :=
  f.trans e.toEmbedding

omit [Fintype V] in
theorem permImageEmbedding_trans (e u : Equiv.Perm V) (f : L↪V) :
    permImageEmbedding (e.trans u) f=permImageEmbedding u (permImageEmbedding e f) := by
  ext x
  rfl

variable [Fintype L]

/-- Any two injective rosters of the same set of labels differ by a host permutation. -/
theorem permImageEmbedding_transitive (f g : L↪V) :
    ∃ e : Equiv.Perm V,permImageEmbedding e f=g := by
  classical
  let u := f.toEquivRange.symm.trans g.toEquivRange
  refine ⟨u.extendSubtype,?_⟩
  ext x
  change u.extendSubtype (f x)=g x
  rw [Equiv.extendSubtype_apply_of_mem u (f x) ⟨x,rfl⟩]
  have h : (⟨f x,⟨x,rfl⟩⟩:Set.range f)=f.toEquivRange x := by rfl
  rw [h]
  change (g.toEquivRange (f.toEquivRange.symm (f.toEquivRange x))).1=g x
  simp

variable [DecidableEq V]

noncomputable def permEmbeddingFibre (f g : L↪V) : Finset (Equiv.Perm V) := by
  classical
  exact Finset.univ.filter (fun e=>permImageEmbedding e f=g)

theorem permEmbeddingFibre_card_constant (f g h : L↪V) :
    (permEmbeddingFibre f g).card=(permEmbeddingFibre f h).card := by
  classical
  obtain ⟨u,hu⟩ := permImageEmbedding_transitive g h
  let e : Equiv.Perm (Equiv.Perm V) := {
    toFun := fun p=>p.trans u
    invFun := fun p=>p.trans u.symm
    left_inv := by intro p; ext x; simp
    right_inv := by intro p; ext x; simp }
  have he : (permEmbeddingFibre f g).map e.toEmbedding=permEmbeddingFibre f h := by
    ext p
    simp only [Finset.mem_map,permEmbeddingFibre,Finset.mem_filter,Finset.mem_univ,true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨q,hq,rfl⟩
      change permImageEmbedding (q.trans u) f=h
      rw [permImageEmbedding_trans,hq,hu]
    · intro hp
      refine ⟨e.symm p,?_,e.apply_symm_apply p⟩
      change permImageEmbedding (p.trans u.symm) f=g
      rw [permImageEmbedding_trans,hp,←hu]
      ext x
      simp [permImageEmbedding]
  rw [←he,Finset.card_map]

end JSP960.BookPrivateCavity.SameM
