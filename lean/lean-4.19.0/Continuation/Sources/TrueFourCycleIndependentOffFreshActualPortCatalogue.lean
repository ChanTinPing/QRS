module

public import TrueFourCycleIndependentOffFreshFormalForkPorts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def offFreshSamePort (t : Offer) (b : OffFreshSameFocusPort) : Edge×Edge×ℕ :=
  let e := if b.1 then (t.a,t.c) else (t.b,t.c)
  (e,e,if b.2 then t.c else e.1)

def offFreshDifferentPort (t : Offer) (b : OffFreshDifferentFocusPort) : Edge×Edge×ℕ :=
  if b then ((t.a,t.c),(t.b,t.c),t.c) else ((t.b,t.c),(t.a,t.c),t.c)

theorem off_fresh_same_port_injective (t : Offer) : Function.Injective (offFreshSamePort t) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [offFreshSamePort,t.ab.ne,t.ab.ne',t.bc.ne,t.bc.ne',
      (t.ab.trans t.bc).ne,(t.ab.trans t.bc).ne'] at h ⊢

theorem off_fresh_different_port_injective (t : Offer) :
    Function.Injective (offFreshDifferentPort t) := by
  intro i j h
  cases i <;> cases j <;> simp [offFreshDifferentPort,t.ab.ne,t.ab.ne'] at h ⊢

/-- The four and two are cardinalities of literal child/anchor
configurations for this birth, not only free Boolean type sizes. -/
theorem off_fresh_actual_port_catalogue_cards (t : Offer) :
    (Finset.univ.image (offFreshSamePort t)).card=4 ∧
    (Finset.univ.image (offFreshDifferentPort t)).card=2 := by
  rw [Finset.card_image_of_injective _ (off_fresh_same_port_injective t),
    Finset.card_image_of_injective _ (off_fresh_different_port_injective t),
    Finset.card_univ,Finset.card_univ]
  exact off_fresh_fixed_common_birth_port_counts

theorem off_fresh_actual_different_port_exhaustive (t : Offer) (e f : Edge) (a : ℕ)
    (he : degreeGateBirthChild t e) (hf : degreeGateBirthChild t f) (hEF : e≠f)
    (ha : a=e.1 ∨ a=e.2) (hb : a=f.1 ∨ a=f.2) :
    (e,f,a)∈Finset.univ.image (offFreshDifferentPort t) := by
  have hA := off_fresh_distinct_fork_spokes_common_anchor t e f he hf hEF a ha hb
  subst a
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl
  · exact (hEF rfl).elim
  · exact Finset.mem_image.mpr ⟨true,by simp,rfl⟩
  · exact Finset.mem_image.mpr ⟨false,by simp,rfl⟩
  · exact (hEF rfl).elim

theorem off_fresh_actual_same_port_exhaustive (t : Offer) (e : Edge) (a : ℕ)
    (he : degreeGateBirthChild t e) (ha : a=e.1 ∨ a=e.2) :
    (e,e,a)∈Finset.univ.image (offFreshSamePort t) := by
  rcases he with rfl|rfl <;> rcases ha with rfl|rfl
  · exact Finset.mem_image.mpr ⟨(true,false),by simp,rfl⟩
  · exact Finset.mem_image.mpr ⟨(true,true),by simp,rfl⟩
  · exact Finset.mem_image.mpr ⟨(false,false),by simp,rfl⟩
  · exact Finset.mem_image.mpr ⟨(false,true),by simp,rfl⟩

#print axioms off_fresh_actual_port_catalogue_cards
#print axioms off_fresh_actual_different_port_exhaustive
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
