module

public import Response.SATGraph.PermutedDeck
@[expose] public section

/-!
# Local conditioning without a surgery algorithm

The ambient experiment is any transitive orbit of colour-preserving
permutations. A conditioning event is invariant when marks are fixed
pointwise. For one-swap-Lipschitz tests we can pay the size of the marks
times the *failure probability*, without assuming the conditioned orbit
is transitive and without implementing a random switch on matchings.
-/

open scoped Classical
open Equiv Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {S A X : Type} {w : S → A}

namespace Shuffle

def exchange {i j : S} (h : w i = w j) : Shuffle w :=
  ⟨Equiv.swap i j,Equiv.apply_swap_eq_self h⟩

def Fix (v : Finset S) (g : Shuffle w) := ∀ i ∈ v, g.val i = i

abbrev Stab (w : S → A) (v : Finset S) := {g : Shuffle w // Fix v g}

instance (v : Finset S) : Nonempty (Stab w v) :=
  ⟨⟨⟨Equiv.refl _,fun _ => rfl⟩,fun _ _ => rfl⟩⟩

variable {v : Finset S}

def earlier (g : Stab w v) : Perm (Stab w v) where
  toFun k := ⟨thenDo k.val g.val,fun i hi => by
    change k.val.val (g.val.val i) = i
    rw [g.property i hi,k.property i hi]⟩
  invFun k := ⟨thenDo k.val (undo g.val),fun i hi => by
    change k.val.val (g.val.val.symm i) = i
    rw [show g.val.val.symm i = i from g.val.val.symm_apply_eq.mpr (g.property i hi).symm,
      k.property i hi]⟩
  left_inv k := by
    apply Subtype.ext; apply Subtype.ext; ext i
    change k.val.val (g.val.val (g.val.val.symm i)) = k.val.val i
    rw [Equiv.apply_symm_apply]
  right_inv k := by
    apply Subtype.ext; apply Subtype.ext; ext i
    change k.val.val (g.val.val.symm (g.val.val i)) = k.val.val i
    rw [Equiv.symm_apply_apply]

theorem exchange_move (g : Shuffle w) {i j : S} (h : w i = w j) :
    thenDo g (exchange h) =
    thenDo (exchange ((g.property i).trans (h.trans (g.property j).symm))) g := by
  apply Subtype.ext
  ext x
  change g.val ((Equiv.swap i j) x) = Equiv.swap (g.val i) (g.val j) (g.val x)
  simp only [Equiv.swap_apply_def,g.val.injective.eq_iff]
  split_ifs <;> rfl

end Shuffle

/-- An action on the physical state space. -/
structure Orbit (w : S → A) (X : Type) where
  act : Shuffle w → Perm X
  mul : ∀ g k x, act (Shuffle.thenDo g k) x = act g (act k x)
  reach : ∀ x y, ∃ g, act g x = y

namespace Orbit
open Shuffle
variable (ρ : Orbit w X) {D : ℝ}

def Step (f : X → ℝ) (D : ℝ) :=
  ∀ x (i j : S) (h : w i = w j), f (ρ.act (exchange h) x) ≤ f x + D

theorem fix_cost (v : Finset S) {f : X → ℝ} (hf : ρ.Step f D) (x : X) (g : Shuffle w) :
    ∃ k : Stab w v, f (ρ.act k.val x) ≤ f (ρ.act g x) + v.card*D := by
  induction v using Finset.induction_on with
  | empty =>
    exact ⟨⟨g,by simp [Fix]⟩,by simp⟩
  | @insert i v hi ih =>
    obtain ⟨k,hk⟩ := ih
    let t := exchange (k.val.property i)
    have ht : Fix (insert i v) (thenDo t k.val) := by
      intro j hj
      change Equiv.swap (k.val.val i) i (k.val.val j) = j
      rcases mem_insert.mp hj with rfl|hj
      · exact Equiv.swap_apply_left _ _
      have hne : j ≠ i := fun e => hi (e ▸ hj)
      have hfix := k.property j hj
      rw [Equiv.swap_apply_of_ne_of_ne (k.val.val.injective.ne hne) (fun e => hne (hfix.symm.trans e)),hfix]
    refine ⟨⟨_,ht⟩,?_⟩
    change f (ρ.act (thenDo t k.val) x) ≤ _
    rw [ρ.mul,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact (hf _ _ _ (k.val.property i)).trans (add_le_add_left hk _)

variable [Fintype S]

def smear (v : Finset S) (f : X → ℝ) (x : X) :=
  avg (uniform (Stab w v)) fun k => f (ρ.act k.val x)

theorem smear_fix (v : Finset S) (f : X → ℝ) (x : X) (k : Stab w v) :
    ρ.smear v f (ρ.act k.val x) = ρ.smear v f x := by
  unfold smear avg
  refine Fintype.sum_equiv (earlier k) _ _ (fun i => ?_)
  exact congrArg ((uniform (Stab w v)).w i * ·)
    (congrArg f (ρ.mul i.val k.val x).symm)

theorem smear_step (v : Finset S) {f : X → ℝ} (hf : ρ.Step f D) :
    ρ.Step (ρ.smear v f) D := by
  intro x i j h
  unfold smear
  rw [← avg_const (uniform (Stab w v)) D,← Probe.add]
  apply Probe.mono
  intro k
  rw [← ρ.mul,exchange_move,ρ.mul]
  exact hf _ _ _ _

theorem oscillation (v : Finset S) {f : X → ℝ} (hf : ρ.Step f D) (x y : X) :
    ρ.smear v f x ≤ ρ.smear v f y + v.card*D := by
  obtain ⟨g,rfl⟩ := ρ.reach x y
  obtain ⟨k,h⟩ := ρ.fix_cost v (ρ.smear_step v hf) x g
  rwa [ρ.smear_fix] at h

variable [Fintype X] [Nonempty X]

theorem smear_avg (v : Finset S) (f : X → ℝ) :
    avg (uniform X) (ρ.smear v f) = avg (uniform X) f := by
  unfold smear avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv => rhs; rw [← avg_const (uniform (Stab w v)) (∑ x, _)]
  unfold avg
  apply sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (ρ.act k.val) _ _ (fun x => ?_)
  simp only [uniform]
  ring

variable (v : Finset S) (E : X → Prop) [DecidablePred E] [Nonempty {x // E x}]

omit [Nonempty X] in
theorem smear_cond (f : X → ℝ) (hc : ∀ g : Stab w v, ∀ x, E x ↔ E (ρ.act g.val x)) :
    avg (uniform {x // E x}) (fun x => ρ.smear v f x.val) =
      avg (uniform {x // E x}) (fun x => f x.val) := by
  unfold smear avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv => rhs; rw [← avg_const (uniform (Stab w v)) (∑ x, _)]
  unfold avg
  apply sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subtypeEquiv (ρ.act k.val) (hc k)) _ _ (fun x => ?_)
  change ((uniform {x // E x}).w x) * ((uniform (Stab w v)).w k * f (ρ.act k.val x.val)) =
    (uniform (Stab w v)).w k * ((uniform {x // E x}).w _ * f (ρ.act k.val x.val))
  simp only [uniform]
  ring

omit [Fintype S] in
theorem condition_avg (f : X → ℝ) (B : ℝ) (hb : ∀ x y, f x ≤ f y + B) :
    avg (uniform {x // E x}) (fun x => f x.val) ≤
      avg (uniform X) f + avg (uniform X) (fun x => if E x then 0 else 1) * B := by
  let U := avg (uniform {x // E x}) (fun x => f x.val)
  have hu (x : X) : U ≤ f x + B := by
    exact (Probe.mono (uniform {y // E y}) (fun y => hb y.val x)).trans_eq (avg_const _ _)
  have hz : avg (uniform X) (fun x => if E x then U-f x else 0) = 0 := by
    have h₁ := Observation.avg_sub (uniform {x // E x}) (fun _ => U) (fun x => f x.val)
    rw [avg_const,show avg _ (fun x : {x // E x} => f x.val) = U from rfl, sub_self] at h₁
    simp only [avg,uniform,← Finset.mul_sum] at h₁ ⊢
    have hn : (0:ℝ) < Fintype.card {x // E x} := by exact_mod_cast Fintype.card_pos
    have h₂ := (mul_eq_zero.mp h₁).resolve_left (inv_ne_zero hn.ne')
    rw [← Finset.sum_filter,Finset.sum_subtype (p := E) _ (fun x => by simp),h₂,mul_zero]
  have he (x : X) : U - f x ≤ (if E x then U-f x else 0) + (if E x then 0 else 1)*B := by
    split <;> linarith [hu x]
  have ha := Probe.mono (uniform X) he
  rw [Observation.avg_sub,avg_const,Probe.add,Probe.scale_right,hz] at ha
  change U ≤ _
  linarith

theorem conditioned {f : X → ℝ} (hf : ρ.Step f D)
    (hc : ∀ g : Stab w v, ∀ x, E x ↔ E (ρ.act g.val x)) :
    avg (uniform {x // E x}) (fun x => f x.val) ≤ avg (uniform X) f +
      avg (uniform X) (fun x => if E x then 0 else 1) * (v.card*D) := by
  have h := condition_avg E (ρ.smear v f) _ (ρ.oscillation v hf)
  rwa [ρ.smear_cond v E f hc, ρ.smear_avg] at h

end Orbit
end Response.SATGraph
