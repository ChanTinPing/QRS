module

public import SATEnergyActualClauseToVarMark
@[expose] public section

/-!
# Variable-to-clause read on an actual Garden matching tape

Every object on the left is read from the conditional physical pool
at the very same encoded prefix. The right records come from the
true conditional macro-position mark law at the current right colour.
The adaptive histogram term is one common original-tape budget.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Pins Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

variable {A X D V : Type} [Fintype A] [Fintype X] {b n : ℕ} [NeZero b] [NeZero n]

set_option maxHeartbeats 1500000 in
theorem actualVarToClauseMark_budget (G : Garden A X D b) (tape : Fin n → X)
    {stock : Bool × A → ℕ}
    (P : Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock)
    (next : List (((Fin n × Fin b) ⊕ (Fin n × Fin b)) × ((Fin n × Fin b) ⊕ (Fin n × Fin b))) →
      (Fin n × Fin b) ⊕ (Fin n × Fin b)) (k : ℕ) (src : Fin n × Fin b)
    (hsrc : traceSource P next k = Sum.inr src)
    (fresh : traceSource P next k ∉ tracePins P.val next k)
    (hstock : stock (col (book G.left tape) (book G.right tape) (traceSource P next k)) <
      Nat.card (UnseenColour (col (book G.left tape) (book G.right tape))
        (tracePins P.val next k) (col (book G.left tape) (book G.right tape) (traceSource P next k))))
    (owner : (Fin n × Fin b) ⊕ (Fin n × Fin b) → V) (seen : Finset V) (bound : ℕ)
    (hdeg : ∀ v∈seen,(Finset.univ.filter fun s => owner s=v).card≤bound)
    (g : X × Fin b → ℝ) {bad : ℝ}
    (hg₀ : ∀ z,0≤g z) (hg₁ : ∀ z,g z≤1) (hb₀ : 0≤bad) (hb₁ : bad≤1) :
    let l := book G.left tape
    let r := book G.right tape
    let c := fun z : X × Fin b => G.left z.1 z.2
    let a := r src
    let q := rawMacroPositionLaw (b:=b) G.q
    let qEmp := empiricalMacroMarkLaw n (fun x (i : Fin b) => (x,i)) tape
    let x := traceSource P next k
    let old := tracePins P.val next k
    letI : Nonempty (Pairing.Pool Bipartite.flip (col l r) stock) := ⟨P⟩
    |Probe.avg (Pins.after (Probe.uniform (Pairing.Pool Bipartite.flip (col l r) stock))
        (keep (fun Q => mateTrace Q.val next k=mateTrace P.val next k)))
        (fun Q => if Q.val.Hole x then bad else
          if owner (Q.val.mate x)∈seen then bad else g (tapeMacroPosition tape (Q.val.mate x))) -
      Probe.avg (colorConditional c q a) g| ≤
      ((stock (col l r x):ℝ)/Nat.card (UnseenColour (col l r) old (col l r x)) +
        ((blockedOpposite Bipartite.flip (col l r) x old).card:ℝ)/Nat.card (FullOpposite Bipartite.flip (col l r) x) +
        ((seen.card*bound:ℕ):ℝ)/Nat.card (FullOpposite Bipartite.flip (col l r) x)) +
        colorMarkBudget c qEmp q := by
  dsimp only
  let l := book G.left tape
  let r := book G.right tape
  let c := fun z : X × Fin b => G.left z.1 z.2
  let a := r src
  let q := rawMacroPositionLaw (b:=b) G.q
  let qEmp := empiricalMacroMarkLaw n (fun x (i : Fin b) => (x,i)) tape
  let x := traceSource P next k
  let old := tracePins P.val next k
  have hxf : x=Sum.inr src := hsrc
  have hflip : Bipartite.flip (col l r x)≠col l r x := by
    rw [hxf]
    intro he
    have hb := congrArg Prod.fst he
    change false=true at hb
    contradiction
  let _ : Nonempty (Pairing.Pool Bipartite.flip (col l r) stock) := ⟨P⟩
  let _ : Nonempty (PinnedPool Bipartite.flip (col l r) stock old P.val.mate) := ⟨⟨P,fun _ _ => rfl⟩⟩
  have hF : Nonempty (FullOpposite Bipartite.flip (col l r) x) :=
    (available_unseen_opposite x fresh (tracePins_closed P.val next k)
      (by simpa only [← Nat.card_eq_fintype_card] using hstock)).map
      (fun y => ⟨y.val,y.property.1⟩)
  have ha : 0<(Response.SATGraph.push q c).w a := by
    change 0<(Response.SATGraph.push (rawMacroPositionLaw (b:=b) G.q)
      (fun z => G.left z.1 z.2)).w a
    rw [gardenPosition_left_colors G]
    exact G.hp a
  refine actual_adaptive_colourRow P next k x old rfl rfl fresh hflip hstock owner seen bound hdeg
    (tapeMacroPosition tape) c qEmp q a ha hF ?_ g bad bad hg₀ hg₁ hb₀ hb₁ hb₀ hb₁
  revert hF
  rw [hxf]
  intro hF
  let _ := hF
  intro f
  let e := leftFullOppositeEquiv l r src
  have hTag (y : FullOpposite Bipartite.flip (col l r) (Sum.inr src)) :
      tapeMacroPosition tape y.val = (tape (e y).val.1,(e y).val.2) := by
    rcases y with ⟨s,hs⟩
    cases s with
    | inl s => rfl
    | inr s =>
      have z := congrArg Prod.fst hs
      change true=false at z
      contradiction
  simp_rw [hTag]
  have hL : (fun s : Slot n b => c (tape s.1,s.2))=l := rfl
  let _ : Nonempty (FullOpposite Bipartite.flip (col (fun (s : Slot n b) => c (tape s.1,s.2)) r) (Sum.inr src)) :=
    hL.symm ▸ hF
  convert actualLeftMacroMark_read n (fun x (i : Fin b) => (x,i)) tape c r src f using 1
  apply uniformAvg_fintype_irrel

#print axioms actualVarToClauseMark_budget
end Response.SATModel.EnergyBridge
