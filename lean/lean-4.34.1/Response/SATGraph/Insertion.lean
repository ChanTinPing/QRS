module

public import Response.SATGraph.Double
public import Response.SATGraph.PaidRepair
@[expose] public section

/-!
# Trial addition on the genuine old pool

For a prescribed block location, remap physical sockets into the common
coordinates of the larger graph. This operation is also applied to
the visible answers. An inadmissible input is never supplied to the
uniform injection sampler.
-/

open scoped Classical
open Real Finset Response.Observation Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Pairing.Fresh

variable {A C S Z J B : Type} [Fintype S] [Fintype Z] [Fintype J] [Fintype A] [Fintype B]
    {rev : A → A} {w : S → A} {v : Z → A}
    (a : B → A) (e : (S ⊕ B) ≃ Z) (hw : ∀ x, v (e x) = Sum.elim w a x)
    (hr : Function.Involutive rev) (j : J → Bool)

def assign (P : Pairing rev w) (F : Record Z J → ℝ) : ℝ :=
  if _h : Nonempty (Attachment P a) then
    avg (uniform (Attachment P a)) fun u => F ((move e hw (P.attach u hr)).showBits j)
  else 0

omit [Fintype Z] [Fintype A] [Fintype J] in
theorem assign_eq (P : Pairing rev w) (F : Record Z J → ℝ)
    [Nonempty (Attachment P a)] :
    assign a e hw hr j P F =
      avg (uniform (Attachment P a)) fun u => F ((move e hw (P.attach u hr)).showBits j) := by
  unfold assign
  split
  · rfl
  · contradiction

theorem assigned (D : Deck C Z) (hc : D.Compatible rev v) (m : Counts C)
    [Nonempty (Pool rev w (fun s => demand rev a s + (D.deal m hc).stock s))]
    (k : A → ℕ) [Nonempty (Pool rev w k)]
    (he : (fun s => demand rev a s + (D.deal m hc).stock s) = k)
    (F : Record Z J → ℝ) :
    bitAvg (insertion a e hw hr j D hc m) F =
      avg (uniform (Pool rev w k)) (fun P => assign a e hw hr j P.val F) := by
  subst k
  rw [bitAvg,insertion,avg_mix]
  apply congrArg (avg _)
  funext P
  rw [avg_push,assign_eq]

end Pairing.Fresh

namespace Bipartite
open Pairing

variable {A L R U V I J : Type} [Fintype A] [Fintype L] [Fintype R]
  [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {l : L → A} {r : R → A} {l' : U → A} {r' : V → A}
  (g : J → Bool × A) (e : ((L ⊕ R) ⊕ J) ≃ (U ⊕ V))
  (he : ∀ x, col l' r' (e x) = Sum.elim (col l r) g x)
  (v : Counts A) (y : I → Bool)

def insert : BitLaw (U ⊕ V) I :=
  if h : ∀ a, v a + Fintype.card J ≤ cap l r a then
    let _ : Nonempty (Pool flip (col l r)
      (fun s => demand flip g s + ((deck l' r').deal (enlarged v g) (compatible l' r')).stock s)) :=
      room g e he h
    Fresh.insertion g e he flip_flip y (deck l' r') (compatible l' r') (enlarged v g)
  else (deck l' r').output (compatible l' r') y (enlarged v g)

theorem insert_mean (h : ∀ a, v a + Fintype.card J ≤ cap l r a)
    (F : Record (U ⊕ V) I → ℝ) :
    bitAvg (insert g e he v y) F =
      avg (uniform (Pool flip (col l r) ((deck l r).deal v (compatible l r)).stock))
        (fun P => Fresh.assign g e he flip_flip y P.val F) := by
  unfold insert
  split
  · let _ : Nonempty (Pool flip (col l r)
        (fun s => demand flip g s + ((deck l' r').deal (enlarged v g) (compatible l' r')).stock s)) :=
      room g e he h
    exact Fresh.assigned g e he flip_flip y (deck l' r') (compatible l' r') (enlarged v g)
      ((deck l r).deal v (compatible l r)).stock (funext (stock_add g e he h)) F
  · contradiction

theorem insert_band {p : Probe.Law A} {N m : ℕ} {d δ c : ℝ}
    (hl : Band p N d (pile l)) (hr : Band p N d (pile r)) (hv : Band p m d v)
    (hs : ∀ a, 2*d+Fintype.card J ≤ ((N:ℝ)-m)*p.w a)
    (hd : 0 ≤ δ)
    (hu : ∀ a, ((N:ℝ)-m)*p.w a + 2*d + Fintype.card J ≤ (N*p.w a-d)*δ)
    (hc : 0 ≤ c) :
    OnRecord c (insert g e he v y) ((deck l' r').output (compatible l' r') y (enlarged v g))
      (Fintype.card J * δ * (Fintype.card J * (8*c))) := by
  have hh := cap_band hl hr hv hs
  unfold insert
  split
  · exact insertion_band g e he hl hr hv hs hd hu y hc
  · contradiction

end Bipartite
end Response.SATGraph
