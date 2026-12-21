module

public import Response.SATGraph.Selection
@[expose] public section

/-!
# Repair on the feasible mixed law

Here the hidden state includes all word and pin information. The public
state is only the disclosed type and transcript, together with the actual
edge set. A raw iid request order is conditioned **only** on fitting the
two inventories. This gives the full exchangeability used for the repair
price, even when we carry the hidden state forward to a second test.
-/

open scoped Classical
open Equiv Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {W X Y Z J A L R : Type} [Fintype W] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype J] [Fintype A] [Fintype L] [Fintype R]

omit [Fintype Y] [Fintype Z] [Fintype J] in
theorem Listed.pull {q : Probe.Law W} {base : X → Y} {ord : X → J ↪ Z}
    {f : W → X} (h : Listed (push q f) base ord) :
    Listed q (base ∘ f) (ord ∘ f) := by
  have hp (w : W) (hw : 0 < q.w w) : 0 < (push q f).w (f w) :=
    mix_pos hw (by simp [atom])
  constructor
  · intro u v hu hv e
    exact h.covers _ _ (hp _ hu) (hp _ hv) e
  · intro g F
    simpa only [avg_push,Function.comp_apply] using h.swap g F

namespace Bipartite
open Pairing

abbrev Ticket (J S : Type) := J ↪ S × S

variable (left : W → L → A) (right : W → R → A) (τ : Probe.Law W) (p : Probe.Law A)
    [DecidableEq J]

def fit (z : W × (J → A)) : Prop :=
  ∀ a, pile z.2 a ≤ cap (left z.1) (right z.1) a

abbrev Feasible (J : Type) [Fintype J] := {z : W × (J → A) // fit left right z}

def sample (J : Type) [Fintype J] [DecidableEq J] :=
  joint τ (fun _ => iid p J)

abbrev admitted (h : bad (sample τ p J) (fit left right) < 1) :=
  select (sample τ p J) (fit left right) h

def shade (z : Feasible left right J) := col (left z.val.1) (right z.val.1)

def plan (z : Feasible left right J) := request z.val.2

instance available_injections (z : Feasible left right J) :
    Nonempty ((blank flip (shade left right z)).Order (plan left right z)) :=
  (fits _ _ _).mpr z.property

def fronts (z : Feasible left right J) : Probe.Law (Ticket J (L ⊕ R)) :=
  push (uniform ((blank flip (shade left right z)).Order (plan left right z)))
    ((blank flip (shade left right z)).ordered)

def profile (seen : W → Y) (z : Feasible left right J × Ticket J (L ⊕ R)) :=
  (seen z.1.val.1,z.2)

def permuteFit (g : Perm J) : Perm (Feasible left right J) :=
  let f (g : Perm J) (z : Feasible left right J) : Feasible left right J :=
    ⟨(z.val.1,z.val.2 ∘ g),fun a => by
      have h := pile_congr (z.val.2 ∘ g) z.val.2 a g (fun _ => rfl)
      exact h.symm.trans_le (z.property a)⟩
  ⟨f g,f g.symm,by intro z; apply Subtype.ext; refine Prod.ext rfl ?_; ext; simp [f],
    by intro z; apply Subtype.ext; refine Prod.ext rfl ?_; ext; simp [f]⟩

variable (h : bad (sample τ p J) (fit left right) < 1) (seen : W → Y)

theorem weights_permute (g : Perm J) (z : Feasible left right J) :
    (admitted left right τ p h).w (permuteFit left right g z) =
    (admitted left right τ p h).w z := by
  unfold admitted select sample
  simp only [joint,iid]
  rw [show (permuteFit left right g z).val.1 = z.val.1 from rfl,
    show (permuteFit left right g z).val.2 = z.val.2 ∘ g from rfl]
  exact congrArg (fun t => τ.w z.val.1*t*_ ) (Equiv.prod_comp g (fun j => p.w (z.val.2 j)))

theorem joint_listed :
    Listed (joint (admitted left right τ p h) (fronts left right))
      (recorded ∘ profile left right seen) Prod.snd := by
  have he : push (joint (admitted left right τ p h) (fronts left right))
      (profile left right seen) =
      orderLaw (admitted left right τ p h) (shade left right)
        (plan left right) (fun z => seen z.val.1) flip := by
    apply law_ext
    intro F
    simp only [avg_push,avg_joint,fronts,profile,orderLaw,avg_mix]
  have ho := order_listed (rev:=flip) (admitted left right τ p h) (shade left right)
        (plan left right) (fun z => seen z.val.1) (permuteFit left right)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (weights_permute left right τ p h)
  rw [← he] at ho
  exact ho.pull

def visible (l : L → A) (r : R → A) (P : Pairing flip (col l r)) :
    Set ((L ⊕ R) × (L ⊕ R)) := {u | P.adj u.1 u.2 ∧ (col l r u.1).1 = false}

omit [Fintype A] [Fintype J] [DecidableEq J] [Fintype L] [Fintype R] in
theorem visible_sew (l : L → A) (r : R → A) (a : J → A)
    (d : (blank flip (col l r)).Order (request a)) :
    visible l r ((blank flip (col l r)).sew d flip_flip) =
      Set.range ((blank flip (col l r)).ordered d) := by
  have hd (j : J) (b : Bool) : (col l r (d.old (j,b))).1 = b :=
    congrArg Prod.fst ((d.label (j,b)).trans (ask_label a j b))
  ext ⟨u,v⟩
  constructor
  · rintro ⟨(hc|⟨j,b,rfl,rfl⟩),hh⟩
    · exact False.elim hc
    · rw [hd] at hh
      subst b
      exact ⟨j,rfl⟩
  · rintro ⟨j,hj⟩
    rw [← hj]
    exact ⟨Or.inr ⟨j,false,rfl,rfl⟩,hd j false⟩

def screen (l : L → A) (r : R → A) (t : Y) (v : A → ℕ) :=
  push (uniform (Pool flip (col l r) ((deck l r).deal v (compatible l r)).stock))
    (fun P => (t,visible l r P.val))

omit [Fintype W] [DecidableEq J] in
theorem screen_order (z : Feasible left right J) (F : Y × Set ((L ⊕ R) × (L ⊕ R)) → ℝ) :
    avg (fronts left right z) (fun u => F (recorded (seen z.val.1,u))) =
      avg (screen (left z.val.1) (right z.val.1) (seen z.val.1) (pile z.val.2)) F := by
  let l := left z.val.1
  let r := right z.val.1
  let a := z.val.2
  let : Nonempty ((blank flip (col l r)).Order (request a)) := available_injections left right z
  let f := fun P => F (seen z.val.1,visible l r P)
  have hh := uniform_requests l r a f
  unfold deckValue at hh
  rw [Deck.uniform_deal _ _ _ flip_flip] at hh
  simp only [f,visible_sew] at hh
  rw [fronts,avg_push,screen,avg_push]
  exact hh

theorem eligible_base :
    push (joint (admitted left right τ p h) (fronts left right))
      (recorded ∘ profile left right seen) =
    mix (after (sample τ p J) (keep (fit left right)))
      (fun z => screen (left z.1) (right z.1) (seen z.1) (pile z.2)) := by
  apply law_ext
  intro F
  rw [avg_push,avg_joint,avg_mix,← avg_select h]
  apply congrArg (avg _)
  funext z
  exact screen_order left right seen z F

end Bipartite
end Response.SATGraph
