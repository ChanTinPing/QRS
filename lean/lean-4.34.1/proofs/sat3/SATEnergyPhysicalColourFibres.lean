module

public import SATEnergyActualColourRead
public import SATEnergyBipartiteRepeat
@[expose] public section

/-!
# Opposite-side physical colour classes are literal mark fibres

The full matching pool for a clause socket is the uniform class on
the variable side with the same colour, and conversely. The word
histogram used in the adaptive bound is therefore the empirical
macro mark law conditioned on that precise colour, not a newly
sampled half-tree.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite
namespace Response.SATModel.EnergyBridge

variable {L R A Z : Type} [Fintype L] [Fintype R] [Fintype A]

def rightFullOppositeEquiv (l : L → A) (r : R → A) (x : L) :
    FullOpposite Bipartite.flip (Bipartite.col l r) (Sum.inl x) ≃ {y : R // r y=l x} where
  toFun y := by
    rcases y with ⟨y,h⟩
    cases y with
    | inl z =>
      have he := congrArg Prod.fst h
      change false=true at he
      contradiction
    | inr z => exact ⟨z,congrArg Prod.snd h⟩
  invFun y := ⟨Sum.inr y.val,Prod.ext rfl y.property⟩
  left_inv y := by
    rcases y with ⟨y,h⟩
    cases y with
    | inl z =>
      have he := congrArg Prod.fst h
      change false=true at he
      contradiction
    | inr z => rfl
  right_inv _ := rfl

def leftFullOppositeEquiv (l : L → A) (r : R → A) (x : R) :
    FullOpposite Bipartite.flip (Bipartite.col l r) (Sum.inr x) ≃ {y : L // l y=r x} where
  toFun y := by
    rcases y with ⟨y,h⟩
    cases y with
    | inl z => exact ⟨z,congrArg Prod.snd h⟩
    | inr z =>
      have he := congrArg Prod.fst h
      change true=false at he
      contradiction
  invFun y := ⟨Sum.inl y.val,Prod.ext rfl y.property⟩
  left_inv y := by
    rcases y with ⟨y,h⟩
    cases y with
    | inl z => rfl
    | inr z =>
      have he := congrArg Prod.fst h
      change true=false at he
      contradiction
  right_inv _ := rfl

variable {X J : Type} [Fintype X] [Fintype J] [Nonempty J] [Fintype Z]

theorem empiricalMacroMarkLaw_push (n : ℕ) [NeZero n] (mark : X → J → Z) (tape : Fin n → X) :
    empiricalMacroMarkLaw n mark tape =
      Response.SATGraph.push (Probe.uniform (Fin n × J)) (fun s : Fin n × J => mark (tape s.1) s.2) := by
  apply Response.SATGraph.law_ext
  intro f
  unfold empiricalMacroMarkLaw macroMarkLaw
  simp only [Response.SATGraph.avg_mix,Response.SATGraph.avg_push]
  unfold Probe.avg Probe.uniform
  rw [Fintype.sum_prod_type]
  push_cast
  simp only [Fintype.card_prod,Nat.cast_mul,Fintype.card_fin,mul_inv,Finset.mul_sum,mul_assoc]


theorem actualRightMacroMark_read (n : ℕ) [NeZero n] (mark : X → J → Z) (tape : Fin n → X)
    (color : Z → A) (l : Fin n × J → A) (x : Fin n × J)
    [Nonempty (FullOpposite Bipartite.flip
      (Bipartite.col l (fun s : Fin n × J => color (mark (tape s.1) s.2))) (Sum.inl x))] (f : Z → ℝ) :
    Probe.avg (Probe.uniform (FullOpposite Bipartite.flip
      (Bipartite.col l (fun s : Fin n × J => color (mark (tape s.1) s.2))) (Sum.inl x)))
      (fun y => f (mark (tape ((rightFullOppositeEquiv l _ x y).val.1))
        ((rightFullOppositeEquiv l _ x y).val.2))) =
      Probe.avg (colorConditional color (empiricalMacroMarkLaw n mark tape) (l x)) f := by
  let e := rightFullOppositeEquiv l (fun s : Fin n × J => color (mark (tape s.1) s.2)) x
  let _ : Nonempty {y : Fin n × J // color (mark (tape y.1) y.2)=l x} := Nonempty.map e inferInstance
  calc
    _ = Probe.avg (Probe.uniform {y : Fin n × J // color (mark (tape y.1) y.2)=l x})
        (fun y => f (mark (tape y.val.1) y.val.2)) := uniform_avg_equiv e (fun y => f (mark (tape y.val.1) y.val.2))
    _ = _ := by
      rw [empiricalMacroMarkLaw_push]
      exact (uniformColorConditional_read (fun s : Fin n × J => mark (tape s.1) s.2) color (l x) f).symm

theorem actualLeftMacroMark_read (n : ℕ) [NeZero n] (mark : X → J → Z) (tape : Fin n → X)
    (color : Z → A) (r : Fin n × J → A) (x : Fin n × J)
    [Nonempty (FullOpposite Bipartite.flip
      (Bipartite.col (fun s : Fin n × J => color (mark (tape s.1) s.2)) r) (Sum.inr x))] (f : Z → ℝ) :
    Probe.avg (Probe.uniform (FullOpposite Bipartite.flip
      (Bipartite.col (fun s : Fin n × J => color (mark (tape s.1) s.2)) r) (Sum.inr x)))
      (fun y => f (mark (tape ((leftFullOppositeEquiv _ r x y).val.1))
        ((leftFullOppositeEquiv _ r x y).val.2))) =
      Probe.avg (colorConditional color (empiricalMacroMarkLaw n mark tape) (r x)) f := by
  let e := leftFullOppositeEquiv (fun s : Fin n × J => color (mark (tape s.1) s.2)) r x
  let _ : Nonempty {y : Fin n × J // color (mark (tape y.1) y.2)=r x} := Nonempty.map e inferInstance
  calc
    _ = Probe.avg (Probe.uniform {y : Fin n × J // color (mark (tape y.1) y.2)=r x})
        (fun y => f (mark (tape y.val.1) y.val.2)) := uniform_avg_equiv e (fun y => f (mark (tape y.val.1) y.val.2))
    _ = _ := by
      rw [empiricalMacroMarkLaw_push]
      exact (uniformColorConditional_read (fun s : Fin n × J => mark (tape s.1) s.2) color (r x) f).symm

#print axioms empiricalMacroMarkLaw_push
#print axioms actualRightMacroMark_read
#print axioms actualLeftMacroMark_read
end Response.SATModel.EnergyBridge
