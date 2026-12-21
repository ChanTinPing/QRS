module

public import SATEnergyFixedWindowAddress
public import SATEnergyRedrawGarden
public import SATEnergyActualColourRead
public import SATEnergyFixedWindowRetained
public import SATEnergyFixedWindowRounded
public import SATEnergyFixedWindowRedraw
@[expose] public section

/-! Marked incidence under independent redraw. The distributional
identity is about a fresh *joint* observation of the whole word and the
marked index in it. There is no conditional independence approximation
between sibling colours. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn
set_option Elab.async false
set_option maxHeartbeats 125000

section Helpers
variable {A : Type}
theorem cast_word {n m : ℕ} (e : n = m) (f : Fin n → A) (g : Fin m → A)
    (j : Fin n) (h : ∀ k, f k = g (finCongr e k)) :
    (⟨⟨n,f⟩,j⟩ : AtWordPort A) = ⟨⟨m,g⟩,finCongr e j⟩ := by
  subst m
  have hf : f = g := funext h
  rw [hf]
  rfl
end Helpers

namespace Marked
variable {Y V : Type} [Fintype Y] [Fintype V] {u : ℕ} [NeZero u]
    (degree : V → ℕ) (l : Ports u → Bool × Y)
    (r : OrderedVariablePorts degree → Bool × Y)
    (h : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a})

abbrev redL (x : RedrawState degree r u) (i : Fin (u*3)) :=
  baseColour l (leftPerm degree r (x (leftOwner u V i)) i)
abbrev redR (x : RedrawState degree r u) (i : Fin (u*3)) :=
  baseColour l (rightPerm degree l r h (x (rightOwner degree l r h i)) i)
abbrev toL (i : Fin (u*3)) := clPort l (finProdFinEquiv.symm i)
abbrev toR (i : Fin (u*3)) := varPort r (rightIndex degree l r h i)
abbrev namedL (x : RedrawState degree r u) (i : Fin (u*3)) :=
  clPort (exposedL (redL degree l r) x) (finProdFinEquiv.symm i)
abbrev namedR (x : RedrawState degree r u) (i : Fin (u*3)) :=
  varPort (exposedR l r h (redR degree l r h) x) (rightIndex degree l r h i)

omit [Fintype Y] [Fintype V] [NeZero u] in
theorem readL (x : RedrawState degree r u) (i : Fin (u*3)) :
    namedL degree l r x i = toL l (leftPerm degree r (x (leftOwner u V i)) i) := by
  obtain ⟨⟨v,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp [namedL,toL,clPort,exposedL,redL,leftOwner,baseColour,leftPerm]

omit [Fintype Y] [NeZero u] in
theorem readR (x : RedrawState degree r u) (i : Fin (u*3)) :
    namedR degree l r h x i =
      toR degree l r h (rightPerm degree l r h (x (rightOwner degree l r h i)) i) := by
  let E := rightIndex degree l r h
  obtain ⟨⟨v,j⟩,rfl⟩ := E.symm.surjective i
  have re (a : OrderedVariablePorts degree) : baseColour l (E.symm a) = r a := by
    have he : r (E (E.symm a)) = baseColour l (E.symm a) := balancedSocketEquiv_color l r h _
    rw [Equiv.apply_symm_apply] at he
    exact he.symm
  let z := (x (Sum.inr v)).2
  let e := (congrArg Sigma.fst (z.2 v)).symm
  change varPort (exposedR l r h (redR degree l r h) x) (E (E.symm ⟨v,j⟩)) =
    varPort r (E (E.symm (variablePerm degree r (x (Sum.inr (E (E.symm ⟨v,j⟩)).1)).2
      (E (E.symm ⟨v,j⟩)))))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  apply cast_word e _ (fun k => r ⟨z.1 v,k⟩) j
  intro k
  change baseColour l (E.symm (variablePerm degree r (x (Sum.inr (E (E.symm ⟨v,k⟩)).1)).2
    (E (E.symm ⟨v,k⟩)))) = _
  rw [Equiv.apply_symm_apply,re]
  rfl

section
variable {O I S A T : Type} [Fintype O] [DecidableEq O] [Fintype I] [Nonempty I] [Fintype S]

theorem seed_mark (q : Probe.Law S) (owner : I → O) (p : S → Equiv.Perm I)
    (c : I → A) (f : I → T) (observe : (O → S) → I → T)
    (read : ∀ x i, observe x i = f (p (x (owner i)) i)) (g : A → T → ℝ) :
    avg (macroMarkLaw (iid q O) (fun x i => (x,i))) (fun z =>
      g (c (p (z.1 (owner z.2)) z.2)) (observe z.1 z.2)) =
    avg (Probe.uniform I) (fun i => g (c i) (f i)) := by
  simp only [macroMarkLaw,avg_mix,avg_push,read]
  have unif (u : I → ℝ) : avg (Probe.uniform I) u =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, u i := by
    simp only [avg, Probe.uniform, mul_sum]
  simp_rw [unif]
  rw [Probe.scale,redraw_total q owner p (fun i => g (c i) (f i))]
end

omit [Fintype Y] in
theorem avgL (g : LiveMacroColour (baseColour l) → AtWordPort (Bool × Y) → ℝ) :
    let G := redrawGarden degree l r h
    avg (rawMacroPositionLaw (b:=u*3) G.q) (fun z => g (G.left z.1 z.2)
      (namedL degree l r z.1 z.2)) =
    avg (Probe.uniform (Fin (u*3))) (fun i => g (live l i) (toL l i)) :=
  seed_mark (Probe.uniform (Seed degree r u)) (leftOwner u V)
    (leftPerm degree r) (live l) (toL l) (namedL degree l r) (readL degree l r) g

omit [Fintype Y] in
theorem avgR (g : LiveMacroColour (baseColour l) → AtWordPort (Bool × Y) → ℝ) :
    let G := redrawGarden degree l r h
    avg (rawMacroPositionLaw (b:=u*3) G.q) (fun z => g (G.right z.1 z.2)
      (namedR degree l r h z.1 z.2)) =
    avg (Probe.uniform (Fin (u*3))) (fun i => g (live l i) (toR degree l r h i)) :=
  seed_mark (Probe.uniform (Seed degree r u)) (rightOwner degree l r h)
    (rightPerm degree l r h) (live l) (toR degree l r h) (namedR degree l r h) (readR degree l r h) g

omit [Fintype Y] in
theorem avgRoot (g : AtWordPort (Bool × Y) → ℝ) :
    let G := redrawGarden degree l r h
    avg G.q (fun x => avg (Probe.uniform (Fin u))
      (fun j => g (clPort (exposedL (redL degree l r) x) (j,0)))) =
    avg (Probe.uniform (Fin u)) (fun j => g (clPort l (j,0))) := by
  let q := Probe.uniform (Seed degree r u)
  let p := fun z : Seed degree r u => z.1
  let o := fun j : Fin u => (Sum.inl j : Owners u V)
  let F := fun j : Fin u => g (clPort l (j,0))
  have hz (x : RedrawState degree r u) (j : Fin u) :
      g (clPort (exposedL (redL degree l r) x) (j,0)) = F (p (x (o j)) j) := by
    simpa [F,p,o,namedL,toL,leftPerm,leftOwner] using congrArg g (readL degree l r x (finProdFinEquiv (j,0)))
  have hu (a : Fin u → ℝ) : avg (Probe.uniform (Fin u)) a =
      (Fintype.card (Fin u) : ℝ)⁻¹ * ∑ i, a i := by simp only [avg,Probe.uniform,mul_sum]
  change avg (iid q (Owners u V)) _ = avg (Probe.uniform (Fin u)) F
  simp_rw [hz,hu]
  rw [Probe.scale,redraw_total q o p F]

#print axioms avgRoot
#print axioms avgL
#print axioms avgR
end Marked
end Response.SATModel.EnergyBridge.WindowTrace
end

noncomputable section
open scoped Classical ENNReal
open MeasureTheory Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn
set_option Elab.async false
set_option maxHeartbeats 125000

section Law
variable {Z I A X : Type} [Fintype Z] [Fintype I] [Nonempty I] [Fintype A] [Countable X]

theorem colour_draw (q : Probe.Law Z) (c : Z → A) (c' : I → A)
    (f : Z → AtWordPort X) (f' : I → AtWordPort X)
    (same : ∀ g : A → AtWordPort X → ℝ, avg q (fun z => g (c z) (f z)) =
      avg (Probe.uniform I) (fun i => g (c' i) (f' i)))
    (pad : X) (a : A) [hn : Nonempty {i // c' i = a}]
    (ha : 0 < (Response.SATGraph.push q c).w a) :
    draw (colorConditional c q a) f =
      uniformDraw pad (fun i : {i // c' i = a} => f' i.val) := by
  rw [uniformDraw,dite_eq_left hn]
  have hid : Response.SATGraph.push (Probe.uniform I) id = Probe.uniform I :=
    Response.SATGraph.law_ext (fun g => by rw [avg_push]; rfl)
  apply Measure.ext_of_singleton
  intro p
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (draw (colorConditional c q a) f).real {p} =
    (draw (Probe.uniform {i // c' i = a}) (fun i => f' i.val)).real {p}
  rw [draw_point,draw_point]
  have h := @uniformColorConditional_read I I A _ _ _ _ (id : I → I) c' a hn (fun i => if f' i = p then 1 else 0)
  rw [hid] at h
  exact (same_posterior q (Probe.uniform I) c c' f f' same a ha
    (fun t => if t = p then 1 else 0)).trans h

omit [Countable X] in
theorem marked_draw_unfold (q : Probe.Law Z) (f : Z → AtWordPort X)
    (g : AtWordPort X → ℝ≥0∞) :
    (∑' p, draw q f {p} * g p) = ∑' z, ENNReal.ofReal (q.w z) * g (f z) := by
  simp only [draw,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => (CompleteLattice.summable (α := ℝ≥0∞))),tsum_fintype]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [tsum_eq_single (f z)]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · intro p hp
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator,Ne.symm hp]

end Law

section Tables
variable {A C V : Type} [Fintype C] [Fintype V]
variable (cc : C → ℕ) (cw : C → CountedReport A) (h3 : ∀ c, (cw c).1 = 3)
variable (vc : V → ℕ) (vw : V → CountedReport A)
variable (S : Finset (VariableRows vc)) (hIso : ∀ r ∈ S, varRowDegree vc vw r = 0)

theorem flatten_clause (q : Ports (integerMacroCount cc)) :
    clPort (clauseTableColour cc cw h3) q =
      let z := countedClausePortsEquiv cc cw h3 q
      (⟨cw z.1.1,z.2⟩ : AtWordPort A) := by
  let c := ((Fintype.equivFin (CountedWordRows cc)).symm q.1).1
  apply cast_word (h3 c).symm _ (cw c).2 q.2
  intro k
  rfl

theorem table_clause (pad a : A) :
    uniformDraw pad (fun q : physicalClauseFibre cc cw h3 a =>
      clPort (clauseTableColour cc cw h3) q.val) =
    markedDraw pad cc cw a := by
  simp_rw [flatten_clause]
  exact clause_draw cc cw h3 pad a

include hIso in
theorem table_variable (pad a : A)
    (h : ∀ x, Nat.card {k // clauseTableColour cc cw h3 k = x} =
      Nat.card {j // retainedTableColour vc vw S j = x}) :
    uniformDraw pad (fun q : physicalClauseFibre cc cw h3 a =>
      varPort (retainedTableColour vc vw S) (balancedSocketEquiv (clauseTableColour cc cw h3)
        (retainedTableColour vc vw S) h q.val)) =
    markedDraw pad vc vw a := by
  exact variable_draw cc cw h3 vc vw S hIso pad a h

end Tables

#print axioms colour_draw
#print axioms marked_draw_unfold
#print axioms table_clause
#print axioms table_variable
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! Actual new sampler (not the deterministic budget witness). -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn
set_option Elab.async false
set_option maxHeartbeats 125000

namespace Marked
variable {Y V : Type} [Fintype Y] [Fintype V] {u : ℕ} [NeZero u]
    (degree : V → ℕ) (l : Ports u → Bool × Y)
    (r : OrderedVariablePorts degree → Bool × Y)
    (h : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a})

theorem toClause (pad : Bool × Y) (a : LiveMacroColour (baseColour l)) :
    let G := redrawGarden degree l r h
    draw (colorConditional (fun z => G.left z.1 z.2)
      (rawMacroPositionLaw (b:=u*3) G.q) a) (fun z => namedL degree l r z.1 z.2) =
      uniformDraw pad (fun z : {i // l i = a.val} => clPort l z.val) := by
  let G := redrawGarden degree l r h
  let e : {i // live l i = a} ≃ {i // l i = a.val} :=
    Equiv.subtypeEquiv finProdFinEquiv.symm (fun _ => Subtype.ext_iff)
  have : Nonempty {i // live l i = a} :=
    let ⟨i,hi⟩ := a.property
    ⟨⟨i,Subtype.ext hi⟩⟩
  have ha : 0 < (Response.SATGraph.push (rawMacroPositionLaw (b:=u*3) G.q)
    (fun z => G.left z.1 z.2)).w a := by
    rw [gardenPosition_left_colors G]
    exact G.hp a
  refine (colour_draw _ _ (live l) _ _ (avgL degree l r h) pad a ha).trans ?_
  exact @uniformDraw_equiv {i // live l i = a} {i // l i = a.val} (Bool × Y)
    (@Subtype.fintype (Fin (u*3)) (fun i => live l i = a) (fun _ => Classical.propDecidable _) inferInstance) _ pad e (fun z => clPort l z.val)

theorem toVariable (pad : Bool × Y) (a : LiveMacroColour (baseColour l)) :
    let G := redrawGarden degree l r h
    draw (colorConditional (fun z => G.right z.1 z.2)
      (rawMacroPositionLaw (b:=u*3) G.q) a) (fun z => namedR degree l r h z.1 z.2) =
      uniformDraw pad (fun z : {i // l i = a.val} =>
        varPort r (balancedSocketEquiv l r h z.val)) := by
  let G := redrawGarden degree l r h
  let e : {i // live l i = a} ≃ {i // l i = a.val} :=
    Equiv.subtypeEquiv finProdFinEquiv.symm (fun _ => Subtype.ext_iff)
  have : Nonempty {i // live l i = a} :=
    let ⟨i,hi⟩ := a.property
    ⟨⟨i,Subtype.ext hi⟩⟩
  have ha : 0 < (Response.SATGraph.push (rawMacroPositionLaw (b:=u*3) G.q)
    (fun z => G.right z.1 z.2)).w a := by
    rw [gardenPosition_right_colors G]
    exact G.hp a
  refine (colour_draw _ _ (live l) _ _ (avgR degree l r h) pad a ha).trans ?_
  exact @uniformDraw_equiv {i // live l i = a} {i // l i = a.val} (Bool × Y)
    (@Subtype.fintype (Fin (u*3)) (fun i => live l i = a) (fun _ => Classical.propDecidable _) inferInstance) _ pad e (fun z => varPort r (balancedSocketEquiv l r h z.val))

#print axioms toClause
#print axioms toVariable
end Marked
end Response.SATModel.EnergyBridge.WindowTrace
end
