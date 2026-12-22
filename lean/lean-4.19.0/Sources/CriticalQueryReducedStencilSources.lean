module

public import CriticalQueryReducedAncestryOrdinal
@[expose] public section

/-! Every vertex retained by a reduced stencil has exactly one source:
an actual restart, a long mixed connector, or its literal short
parent edge. The terminal atom bound uses a fixed host-label assignment
on all such retained vertices. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V]

inductive ReducedStencilSource (F : AbstractOrdinalFIFO) (pos : I→ℕ) (i : I) where
  | root (root : F.parent (pos i)=none)
  | mixed (s : ℕ) (path : OrdinalAncestryChain F s)
      (tip : path.vertex (Fin.last s)=pos i)
  | short (parent : I) (old : pos parent<pos i) (edge : F.parent (pos i)=some (pos parent))

def ReducedStencilSource.touches {F : AbstractOrdinalFIFO} {pos : I→ℕ} {i : I}
    (S : ReducedStencilSource F pos i) (k : ℕ) : Prop :=
  match S with
  | .root _ => pos i=k
  | .short _ _ _ => pos i=k
  | .mixed s path _ => ∃ j : Fin s,path.vertex j.succ=k

def ReducedStencilSource.weight {F : AbstractOrdinalFIFO} {pos : I→ℕ} {i : I}
    (S : ReducedStencilSource F pos i) (P : V→FiniteLaw V) (val : I→V) : ℝ :=
  match S with
  | .root _ => 2/(Fintype.card V:ℝ)
  | .short j _ _ => 2*(P (val j)).mass (val i)
  | .mixed s _ _ => (2:ℝ)^s*(4/(Fintype.card V:ℝ))

def ReducedStencilSource.factor {F : AbstractOrdinalFIFO} {pos : I→ℕ} {i : I}
    (S : ReducedStencilSource F pos i) (P : V→FiniteLaw V) (val : I→V) (err : ℝ) :
    LiteralConnectorSpec F V :=
  match S with
  | .root _ => literalRootFactor F (pos i) (val i)
  | .short j hOld hEdge => literalPinnedEdgeFactor P F (pos i) (pos j) hOld hEdge (val j) (val i) err
  | .mixed _ path _ => literalMixedSuffixFactor path (val i)

omit [DecidableEq V] in
theorem reduced_source_factor_touches {F : AbstractOrdinalFIFO} {pos : I→ℕ} {i : I}
    (S : ReducedStencilSource F pos i) (P : V→FiniteLaw V) (val : I→V) (err : ℝ) (k : ℕ) :
    (S.factor P val err).touches k↔S.touches k := by
  cases S with
  | root hP =>
    constructor
    · intro ht
      rcases ht with h | ⟨j,_⟩
      · exact h.2
      · exact j.elim0
    · intro ht
      exact Or.inl ⟨rfl,ht⟩
  | mixed s path hTail =>
    simp [ReducedStencilSource.factor,LiteralConnectorSpec.touches,literalMixedSuffixFactor,
      ReducedStencilSource.touches]
  | short j hOld hP =>
    constructor
    · intro ht
      rcases ht with ⟨h,_⟩|⟨a,ha⟩
      · cases h
      · have ha0 : a=(⟨0, by exact Nat.zero_lt_one⟩ : Fin ((ReducedStencilSource.short j hOld hP).factor P val err).steps) :=
          Fin.ext (congrArg Fin.val (Fin.eq_zero (a : Fin 1)))
        subst a
        exact ha
    · intro ht
      exact Or.inr ⟨⟨0,by exact Nat.zero_lt_one⟩,ht⟩

omit [DecidableEq V] in
theorem reduced_source_factor_last {F : AbstractOrdinalFIFO} {pos : I→ℕ} {i : I}
    (S : ReducedStencilSource F pos i) (P : V→FiniteLaw V) (val : I→V) (err : ℝ) :
    let c := S.factor P val err
    c.chain.vertex (Fin.last c.steps)=pos i := by
  cases S with
  | root hP => rfl
  | short j hOld hP => rfl
  | mixed s path hTail => exact hTail

omit [DecidableEq V] in
theorem reduced_source_factor_allowed_at_assignment {F : AbstractOrdinalFIFO} {pos : I→ℕ} {i : I}
    (S : ReducedStencilSource F pos i) (P : V→FiniteLaw V) (val : I→V) (err : ℝ)
    (d : V) (ls : List V) (hVal : ∀ j,ls.getD (pos j) d=val j) :
    let c := S.factor P val err
    c.allowed (ls.getD c.anchor d) := by
  cases S with
  | root hP => exact True.intro
  | short j hOld hP => exact hVal j
  | mixed s path hTail => exact True.intro

omit [DecidableEq V] in
theorem reduced_source_factor_cost_le_add_err {F : AbstractOrdinalFIFO} {pos : I→ℕ} {i : I}
    (S : ReducedStencilSource F pos i) (P : V→FiniteLaw V) (val : I→V) (err : ℝ) (he : 0≤err) :
    (S.factor P val err).cost≤S.weight P val+err := by
  cases S <;> simp [ReducedStencilSource.factor,ReducedStencilSource.weight,literalRootFactor,
    literalPinnedEdgeFactor,literalMixedSuffixFactor,he]

omit [Fintype V] in
theorem literal_connector_terminal_register
    {F : AbstractOrdinalFIFO} (c : LiteralConnectorSpec F V) (d : V) (ls : List V)
    (hTip : c.chain.vertex (Fin.last c.steps)<ls.length)
    (hAllow : c.allowed (ls.getD c.anchor d)) :
    c.register d ls=.active 0 (ls.getD (c.chain.vertex (Fin.last c.steps)) d) := by
  have hA : c.anchor<ls.length :=
    (c.chain.strictly.monotone (Fin.zero_le (Fin.last c.steps))).trans_lt hTip
  have hStep := ordinal_chain_progress_at_full_path c.chain ls.length hTip
  have hP : ordinalChainPosition c.chain ls.length=Fin.last c.steps := Fin.ext hStep
  simp only [LiteralConnectorSpec.register,ite_eq_left hA,ite_eq_left hAllow,hStep,hP,Nat.sub_self]

#print axioms reduced_source_factor_touches
#print axioms literal_connector_terminal_register
end
end JSP960.CriticalQuery.FixedSample
