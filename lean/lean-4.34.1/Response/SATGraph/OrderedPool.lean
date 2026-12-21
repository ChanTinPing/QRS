module

public import Response.SATGraph.Sew
public import Response.SATGraph.Bipartite
@[expose] public section

/-!
# The unordered law of an ordered pairing experiment

Two descriptions, one coupling all counts using a single deck and one
exposing an order by sampling injections, produce exactly the same graph
on labelled sockets. The latter is available only for feasible counts.
-/

open scoped Classical
open Equiv Fintype Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {A S J : Type} {rev : A → A} {w : S → A} {a : J → A}

namespace Pairing

def paint (g : Shuffle w) (d : (blank rev w).Order a) : (blank rev w).Order a where
  old z := g.val (d.old z)
  inj := g.val.injective.comp d.inj
  unused _ _ h := h
  label z := (g.property _).trans (d.label z)

def repaint (rev : A → A) (a : J → A) (g : Shuffle w) :
    Perm ((blank rev w).Order a) where
  toFun := paint g
  invFun := paint (Shuffle.undo g)
  left_inv _ := Attachment.ext fun _ => g.val.symm_apply_apply _
  right_inv _ := Attachment.ext fun _ => g.val.apply_symm_apply _

theorem sew_paint (d : (blank rev w).Order a) (g : Shuffle w)
    (hr : Function.Involutive rev) :
    (blank rev w).sew (paint g d) hr = ((blank rev w).sew d hr).relabel g := by
  apply Pairing.ext
  intro x y
  obtain ⟨u,rfl⟩ := g.val.surjective x
  obtain ⟨v,rfl⟩ := g.val.surjective y
  rw [relabel_adj]
  simp only [sew,paint,blank,g.val.injective.eq_iff]

variable [Fintype S] [Fintype A] [Fintype J]

omit [Fintype A] in
theorem blank_stock (rev : A → A) (w : S → A) (s : A) :
    (blank rev w).stock s = card {x // w x = s} := by
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl S)
  simp [blank,Hole]

theorem order_uniform [Nonempty ((blank rev w).Order a)]
    (hr : Function.Involutive rev) (Q : Pairing rev w)
    (hq : ∀ d : (blank rev w).Order a, ((blank rev w).sew d hr).stock = Q.stock)
    (f : Pairing rev w → ℝ) :
    avg (uniform ((blank rev w).Order a)) (fun d => f ((blank rev w).sew d hr)) =
    avg (uniform (Pool rev w Q.stock)) (fun P => f P.val) := by
  let F (d : (blank rev w).Order a) (g : Shuffle w) :=
    f (((blank rev w).sew d hr).relabel g)
  have h₁ (d : (blank rev w).Order a) :
      avg (uniform (Shuffle w)) (F d) = avg (uniform (Pool rev w Q.stock)) (fun P => f P.val) := by
    unfold F
    have eq (k k' : A → ℕ) [Nonempty (Pool rev w k)] [Nonempty (Pool rev w k')]
        (h : k = k') : avg (uniform (Pool rev w k)) (fun P => f P.val) =
          avg (uniform (Pool rev w k')) (fun P => f P.val) := by cases h; rfl
    exact (shuffle_uniform _ hr f).trans (eq _ _ (hq d))
  have h₂ (g : Shuffle w) :
      avg (uniform ((blank rev w).Order a)) (fun d => F d g) =
      avg (uniform ((blank rev w).Order a)) (fun d => f ((blank rev w).sew d hr)) := by
    unfold F avg
    simp only [← sew_paint]
    exact Equiv.sum_comp (repaint rev a g) (fun d =>
      (uniform ((blank rev w).Order a)).w d * f ((blank rev w).sew d hr))
  have h := Probe.swap (uniform ((blank rev w).Order a)) (uniform (Shuffle w)) F
  simp only [h₁,h₂,avg_const] at h
  exact h.symm

def deckValue {C : Type} (D : Deck C S) (v : C → ℕ)
    (hc : D.Compatible rev w) (f : Pairing rev w → ℝ) : ℝ :=
  avg (uniform (Shuffle w)) (fun e => f ((D.shuffled e).deal v (D.shuffled_compatible e hc)))

theorem order_deck {C : Type} (D : Deck C S) (v : C → ℕ)
    (hc : D.Compatible rev w) [Nonempty ((blank rev w).Order a)]
    (hr : Function.Involutive rev)
    (hq : ∀ d : (blank rev w).Order a, ((blank rev w).sew d hr).stock = (D.deal v hc).stock)
    (f : Pairing rev w → ℝ) :
    avg (uniform ((blank rev w).Order a)) (fun d => f ((blank rev w).sew d hr)) =
    deckValue D v hc f :=
  (order_uniform hr _ hq f).trans (D.uniform_deal v hc hr f).symm

end Pairing
namespace Bipartite
open Pairing

def request (a : J → A) (j : J) : Bool × A := (false,a j)

theorem ask_label (a : J → A) (j : J) (b : Bool) :
    flip (asks flip (request a) (j,b)) = (b,a j) := by
  cases b <;> rfl

theorem request_count [Fintype J] (a : J → A) (b : Bool) (s : A) :
    demand flip (asks flip (request a)) (b,s) = card {j // a j = s} := by
  let g : {j // a j = s} → Requests flip (asks flip (request a)) (b,s) :=
    fun j => ⟨(j.val,b), (ask_label a j b).trans (congrArg (Prod.mk b) j.property)⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => Subtype.ext (congrArg (fun x => x.val.1) h),?_⟩
    rintro ⟨⟨j,c⟩,e⟩
    rw [ask_label,Prod.mk.injEq] at e
    obtain ⟨rfl,hj⟩ := e
    exact ⟨⟨j,hj⟩,rfl⟩
  unfold demand
  convert (Fintype.card_congr (Equiv.ofBijective g hg)).symm using 1
  congr 2
  exact Subsingleton.elim _ _

variable {L R : Type} [Fintype L] [Fintype R] [Fintype J]
    (l : L → A) (r : R → A)

def used (a : J → A) (s : A) := card {j // a j = s}

theorem fits (a : J → A) :
    Nonempty ((blank flip (col l r)).Order (request a)) ↔ ∀ s, used a s ≤ cap l r s := by
  have hl (s : A) : (blank flip (col l r)).stock (false,s) = card {x // l x = s} := by
    rw [blank_stock]
    convert left_card l r s using 1; congr 2; exact Subsingleton.elim _ _
  have hr (s : A) : (blank flip (col l r)).stock (true,s) = card {x // r x = s} := by
    rw [blank_stock]
    convert right_card l r s using 1; congr 2; exact Subsingleton.elim _ _
  rw [Order,has_attachment]
  constructor
  · intro h s
    exact le_min (by simpa only [used,request_count,hl] using h (false,s))
      (by simpa only [used,request_count,hr] using h (true,s))
  · rintro h ⟨b,s⟩
    rw [request_count]
    cases b
    · rw [hl]; exact le_min_iff.mp (h s) |>.1
    · rw [hr]; exact le_min_iff.mp (h s) |>.2

theorem uniform_requests [Fintype A] (a : J → A)
    [ha : Nonempty ((blank flip (col l r)).Order (request a))]
    (f : Pairing flip (col l r) → ℝ) :
    avg (uniform ((blank flip (col l r)).Order (request a)))
      (fun d => f ((blank flip (col l r)).sew d flip_flip)) =
    deckValue (deck l r) (used a) (compatible l r) f := by
  refine order_deck (a := request a) (deck l r) (used a) (compatible l r) flip_flip ?_ f
  intro d
  funext z
  obtain ⟨b,s⟩ := z
  have he := sew_stock _ d flip_flip (b,s)
  have hf := deal_stock l r (used a) b s
  rw [request_count] at he
  rw [min_eq_right ((fits l r a).mp ha s)] at hf
  have hh : (blank flip (col l r)).stock (b,s) = card {x // col l r x = (b,s)} := by
    convert blank_stock flip (col l r) (b,s) using 1; congr 2; exact Subsingleton.elim _ _
  rw [hh] at he
  exact Nat.add_right_cancel ((Nat.add_comm _ _).trans (he.trans hf.symm))

end Bipartite
end Response.SATGraph
