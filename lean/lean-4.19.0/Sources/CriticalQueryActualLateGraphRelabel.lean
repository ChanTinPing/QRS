module

public import CriticalQueryActualLateGraphGlue
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

def concatenateDisjointPairs {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A×A)) (D : Finset (B×B)) : Finset ((A⊕B)×(A⊕B)) :=
  E.image (Prod.map Sum.inl Sum.inl)∪D.image (Prod.map Sum.inr Sum.inr)

theorem residual_permuting_leaves_whole_relabel_invariant
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Finset (A×A)) (D : Finset (B×B)) (τ : Equiv.Perm B) :
    uniformlyRelabelPairs (concatenateDisjointPairs E (D.image (Prod.map τ τ)))=
      uniformlyRelabelPairs (concatenateDisjointPairs E D) := by
  let σ : Equiv.Perm (A⊕B) := Equiv.sumCongr (Equiv.refl A) τ
  have h : concatenateDisjointPairs E (D.image (Prod.map τ τ))=
    (concatenateDisjointPairs E D).image (Prod.map σ σ) := by
    simp only [concatenateDisjointPairs,image_union,image_image]
    rfl
  rw [h,uniformly_relabel_already_permuted]

def readEnumerationPairs {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (f : I→V) (E : Finset (V×V)) : Finset (I×I) :=
  univ.filter (fun z=>(f z.1,f z.2)∈E)

theorem read_enumeration_permuted {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (f : I→V) (E : Finset (V×V)) (τ : Equiv.Perm I) :
    readEnumerationPairs (f ∘ τ) E=(readEnumerationPairs f E).image (Prod.map τ.symm τ.symm) := by
  ext z
  rcases z with ⟨a,b⟩
  simp only [readEnumerationPairs,mem_filter,mem_univ,true_and,Function.comp_apply,Prod.fst,Prod.snd]
  constructor
  · intro h
    exact mem_image.mpr ⟨(τ a,τ b),mem_filter.mpr ⟨mem_univ _,h⟩,Prod.ext (τ.symm_apply_apply a) (τ.symm_apply_apply b)⟩
  · intro h
    obtain ⟨⟨x,y⟩,hx,he⟩:=mem_image.mp h
    have h1 : x=τ a := (τ.symm_apply_eq.mp (congrArg Prod.fst he))
    have h2 : y=τ b := (τ.symm_apply_eq.mp (congrArg Prod.snd he))
    rw [←h1,←h2]
    exact (mem_filter.mp hx).2

/-- Any two enumerations of a common retained set have exactly the same
uniformly labelled adjacency law. No ordering distribution for the
host labels is asserted before the final independent permutation. -/
theorem uniform_read_enumeration_independent
    {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (S : Finset V) (E : Finset (V×V)) (f g : I≃↥S) :
    uniformlyRelabelPairs (readEnumerationPairs (Subtype.val ∘ f) E)=
      uniformlyRelabelPairs (readEnumerationPairs (Subtype.val ∘ g) E) := by
  let τ : Equiv.Perm I := f.trans g.symm
  have he : Subtype.val ∘ f=(Subtype.val ∘ g) ∘ τ := by
    funext i
    change (f i).val=(g (g.symm (f i))).val
    rw [Equiv.apply_symm_apply]
  rw [he,read_enumeration_permuted,uniformly_relabel_already_permuted]

/-- Physical no-cross-edge condition yields an exact block diagonal
identity after assigning separate ordinal names to the two rosters. -/
theorem read_separate_enumerations_assemble
    {A B V : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq V]
    (f : A→V) (g : B→V) (E : Finset (V×V))
    (hL : ∀ a b,(f a,g b)∉E) (hR : ∀ a b,(g b,f a)∉E) :
    readEnumerationPairs (Sum.elim f g) E=
      concatenateDisjointPairs (readEnumerationPairs f E) (readEnumerationPairs g E) := by
  ext ab
  rcases ab with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [readEnumerationPairs,concatenateDisjointPairs,hL,hR,Prod.ext_iff]

#print axioms residual_permuting_leaves_whole_relabel_invariant
#print axioms uniform_read_enumeration_independent
#print axioms read_separate_enumerations_assemble
end
end JSP960.CriticalQuery.FixedSample
