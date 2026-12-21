module

public import CriticalQueryTrueResidualForestSixthPatternMoment
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def sixWalkRolesEquiv : SixWalkTuple X ≃ (Fin 6→X) where
  toFun := sixWalkRoles
  invFun f := (f 0,f 3,f 4,f 5,f 1,f 2)
  left_inv a := by rcases a with ⟨x,y,w,z,u,v⟩; rfl
  right_inv f := by funext i; fin_cases i <;> rfl

theorem sixWalkTuple_mem_iff (H : Finset X) (a : SixWalkTuple X) :
    a∈sixWalkTuples H ↔ ∀ i,sixWalkRoles a i∈H := by
  rcases a with ⟨x,y,w,z,u,v⟩
  simp only [sixWalkTuples,mem_product]
  constructor
  · rintro ⟨hx,hy,hw,hz,hu,hv⟩ i
    fin_cases i
    · exact hx
    · exact hu
    · exact hv
    · exact hy
    · exact hw
    · exact hz
  · intro h
    exact ⟨h 0,h 3,h 4,h 5,h 1,h 2⟩

abbrev SixPatternVertex (c : Fin 6→Fin 6) := {i // i∈sixPatternVertices c}

def sixPatternAt (c : Fin 6→Fin 6) (i : Fin 6) : SixPatternVertex c :=
  ⟨c i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

abbrev SixPatternAssign (H : Finset X) (c : Fin 6→Fin 6) :=
  {a : SixWalkTuple X // a∈sixWalkTuples H ∧ sixCanon (sixWalkRoles a)=c}

abbrev SixPatternEmbed (H : Finset X) (c : Fin 6→Fin 6) :=
  {g : SixPatternVertex c→X // Function.Injective g ∧ ∀ i,g i∈H}

theorem sixCanon_relabel_pattern (c : Fin 6→Fin 6)
    (hmin : ∀ i,c i ≤ i) (hid : ∀ i,c (c i)=c i)
    (g : SixPatternVertex c→X) (hg : Function.Injective g) :
    sixCanon (fun i=>g (sixPatternAt c i))=c := by
  classical
  funext i
  let f := fun i=>g (sixPatternAt c i)
  have he : f (c i)=f i := congrArg g (Subtype.ext (hid i))
  have h1 : sixCanon f i≤c i :=
    min'_le (univ.filter (fun j=>f j=f i)) _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  have h2 : c i≤sixCanon f i := by
    have h := congrArg Subtype.val (hg (sixCanon_value f i))
    change c (sixCanon f i)=c i at h
    rw [←h]
    exact hmin _
  exact le_antisymm h1 h2

/-- The exact finite fiber of one equality pattern is isomorphic to
injective assignments of its actual distinct vertices. -/
def sixPatternEmbeddingEquiv (H : Finset X) (c : Fin 6→Fin 6)
    (hmin : ∀ i,c i ≤ i) (hid : ∀ i,c (c i)=c i) :
    SixPatternAssign H c ≃ SixPatternEmbed H c where
  toFun a := ⟨fun i=>sixWalkRoles a.val i.val,by
    constructor
    · intro i j hij
      apply Subtype.ext
      have hh := sixCanon_injective_used (sixWalkRoles a.val)
      rw [a.property.2] at hh
      exact hh i.property j.property hij
    · intro i
      exact (sixWalkTuple_mem_iff H a.val).mp a.property.1 i.val⟩
  invFun g := ⟨sixWalkRolesEquiv.symm (fun i=>g.val (sixPatternAt c i)),by
    constructor
    · apply (sixWalkTuple_mem_iff H _).mpr
      intro i
      change sixWalkRolesEquiv (sixWalkRolesEquiv.symm _) i∈H
      rw [Equiv.apply_symm_apply]
      exact g.property.2 (sixPatternAt c i)
    · change sixCanon (sixWalkRolesEquiv (sixWalkRolesEquiv.symm _))=c
      rw [Equiv.apply_symm_apply]
      exact sixCanon_relabel_pattern c hmin hid g.val g.property.1⟩
  left_inv a := by
    apply Subtype.ext
    apply sixWalkRolesEquiv.injective
    change sixWalkRolesEquiv (sixWalkRolesEquiv.symm (fun i=>sixWalkRoles a.val (c i)))=_
    rw [Equiv.apply_symm_apply]
    funext i
    have he := congrFun a.property.2 i
    rw [←he]
    exact sixCanon_value _ _
  right_inv g := by
    apply Subtype.ext
    funext i
    change sixWalkRolesEquiv (sixWalkRolesEquiv.symm (fun j=>g.val (sixPatternAt c j))) i.val=g.val i
    rw [Equiv.apply_symm_apply]
    apply congrArg g.val
    apply Subtype.ext
    obtain ⟨j,hj,he⟩ := mem_image.mp i.property
    change c i.val=i.val
    rw [←he,hid]

end
end JSP960.CriticalQuery.FixedSample
