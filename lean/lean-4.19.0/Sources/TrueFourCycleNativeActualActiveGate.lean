module

public import TrueFourCycleNativeActualActiveBasin
public import TrueFourCycleInitialEndpointModes
public import TrueFourCycleSharedCoreOneExtra
@[expose] public section

/-! A nonzero two-active mark on distinct physical roots can only
belong to nonisolated seed colours. In particular one exceptional
edge elsewhere in the ledger is not by itself a connecting core. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {m : ℕ} {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

structure ActualTwoSeedPivot {m : ℕ} (P : Presentation O C g os)
    (L : BirthLog m) (offers : Finset Offer) (a b : SeedTag L.seed)
    (target : Offer) where
  k₁ : ℕ
  k₂ : ℕ
  left₁ : O→V
  right₁ : O→V
  left₂ : O→V
  right₂ : O→V
  t₁ : V
  t₂ : V
  c₁ : C
  c₂ : C
  p₁ : List O
  p₂ : List O
  distinct : a≠b
  root₁ : (P.data c₁).focus={a.val}
  root₂ : (P.data c₂).focus={b.val}
  path₁ : PairedPivotPath (P.catalog∘P.next) P.kind target k₁ left₁ right₁ t₁ (P.catalog c₁) p₁
  path₂ : PairedPivotPath (P.catalog∘P.next) P.kind target k₂ left₂ right₂ t₂ (P.catalog c₂) p₂
  admits : ∀ o∈p₁++p₂,P.kind o∈offers ∧ L.asEnrollment.admitted (P.kind o)

variable {P : Presentation O C g os} {L : BirthLog m} {offers : Finset Offer}
variable {a b : SeedTag L.seed} {target : Offer}

theorem ActualTwoSeedPivot.not_isolated_left
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target) :
    ¬passiveBasinIsolated L offers a.val := by
  intro h
  exact isolated_seed_cannot_supply_either_of_two_distinct_active_pivots P L offers a.prop b.prop
    (fun z=>E.distinct (Subtype.ext z)) h target E.root₁ E.root₂ E.path₁ E.path₂ E.admits

def ActualTwoSeedPivot.swap (E : ActualTwoSeedPivot (V:=V) P L offers a b target) :
    ActualTwoSeedPivot (V:=V) P L offers b a target :=
  ⟨E.k₂,E.k₁,E.left₂,E.right₂,E.left₁,E.right₁,E.t₂,E.t₁,E.c₂,E.c₁,E.p₂,E.p₁,
   E.distinct.symm,E.root₂,E.root₁,E.path₂,E.path₁,fun o ho=>
      E.admits o (List.mem_append.mpr (Or.comm.mp (List.mem_append.mp ho)))⟩

theorem ActualTwoSeedPivot.not_isolated_right
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target) :
    ¬passiveBasinIsolated L offers b.val := E.swap.not_isolated_left

theorem ActualTwoSeedPivot.exists_registered_one_extra_gate
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    {u : Edge} (hOne : L.extra⊆{u}) :
    ∃ U∈oneExtraFaces L.asEnrollment offers u,
      ∃ f∈faceEdges U,registryAncestor L f a.val := by
  classical
  by_contra! hN
  apply E.not_isolated_left
  intro U hU hAdm hBirth f hf hRoot
  refine hN U ?_ f hf hRoot
  have hEq : L.extra={u} := by
    obtain ⟨e,_,he⟩ := exceptional_has_extra hAdm hBirth
    exact le_antisymm hOne (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (hOne he)) ▸ he))
  rw [←admittedExceptionals_eq_oneExtraFaces L offers u hEq]
  unfold admittedExceptionalTypes
  simp only [Finset.mem_filter,decide_eq_true_eq]
  exact ⟨hU,hAdm,hBirth⟩

theorem ActualTwoSeedPivot.exact_two_nonisolated_root_labels
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    {k j : SeedTag L.seed} (hIso : ∀ d : SeedTag L.seed,d≠k→d≠j→passiveBasinIsolated L offers d.val) :
    (a=k ∧ b=j) ∨ (a=j ∧ b=k) := by
  classical
  have ha : a=k∨a=j := by
    by_contra! h
    exact E.not_isolated_left (hIso _ h.1 h.2)
  have hb : b=k∨b=j := by
    by_contra! h
    exact E.not_isolated_right (hIso _ h.1 h.2)
  rcases ha with rfl|rfl <;> rcases hb with h|h
  · exact (E.distinct h.symm).elim
  · exact Or.inl ⟨rfl,h⟩
  · exact Or.inr ⟨rfl,h⟩
  · exact (E.distinct h.symm).elim

end
end JSP960.TrueFourCycle

