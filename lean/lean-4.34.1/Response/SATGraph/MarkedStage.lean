module

public import Response.SATGraph.DeletedSeed
@[expose] public section

/-!
# A marked location in the actual random graph stage

The bivariate test may use every hidden word and the entire labelled
graph. Neither an independence of the marked hole from the other
letters of its word nor approximate exchangeability of visible records
is an input.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Bipartite
open Pairing Response.Observation
variable {A X Z Y Y' W L R U V : Type} [Fintype A] [Fintype X] [Fintype Z]
    [Fintype W] [Fintype L] [Fintype R] [Fintype U] [Fintype V]
    {m n h b b' H H' N : ℕ} {q d η δ : ℝ}

namespace Stage

variable (B : Stage A Z Y L R m b H) (M : Stage A X Y' U V n b' H')

def missing := bad (sample B.q B.p (Fin m)) B.event

def draw (B : Stage A Z Y L R m b H) (G : Z → Counts A → ℝ) :=
  avg (select _ _ B.positive) fun z => G z.val.1 (pile z.val.2)

def stipend (h : ℕ) (q η δ : ℝ) :=
  (η+2*(h*δ)) + (2*M.missing + h*(1/Real.sqrt ((m+1:ℝ)*q)) + 2*B.missing)

structure Split (B : Stage A Z Y L R m b H) (M : Stage A X Y' U V n b' H') (W : Type) [Fintype W] (h : ℕ) where
  fresh : Probe.Law W
  drop : X → Z
  load : X → W
  request : W → Fin h → Bool × A
  free : W → Bool × A
  shape : (((L ⊕ R) ⊕ Fin h) ⊕ Unit) ≃ (U ⊕ V)
  prior : B.p = M.p
  dim : n = m+h
  factor : ∀ G : Z → W → ℝ,
    avg M.q (fun x => G (drop x) (load x)) = avg B.q (fun z => avg fresh (G z))
  agree : ∀ x i, col (M.left x) (M.right x) (shape i) =
    Sum.elim (Sum.elim (col (B.left (drop x)) (B.right (drop x))) (request (load x)))
      (fun _ : Unit => free (load x)) i

namespace Split

variable {B M} (s : B.Split M W h)

def refill (F : Z → W → Graph (U ⊕ V) → ℝ) (z : Z) (w : W) (v : Counts A) :=
  fee flip (col (B.left z) (B.right z)) (tally (B.left z) (B.right z) v)
    (fun P => P.growing (s.request w) fun G => F z w (Graph.place s.shape (Graph.pin G)))

theorem average (h₀ : 0 < q) (hp : ∀ a, q ≤ M.p.w a)
    (F : Z → W → Counts A → ℝ) (hF : ∀ z w v, |F z w v| ≤ 1) :
    |M.draw (fun x v => F (s.drop x) (s.load x) (markedRest v (s.request (s.load x)))) -
      B.draw (fun z v => avg s.fresh fun w => F z w v)| ≤
      2*M.missing + h*(1/Real.sqrt ((m+1:ℝ)*q)) + 2*B.missing := by
  have hn : bad (sample B.q M.p (Fin m)) B.event < 1 := by rw [← s.prior]; exact B.positive
  have hx := deleted_seed M.p M.q B.q s.fresh s.drop s.load s.factor s.request h₀ hp
    s.dim M.positive hn F hF
  unfold missing draw
  have hx' (p : Probe.Law A) (a : p = B.p) (hp' : bad (sample B.q p (Fin m)) B.event < 1) :
      avg (select _ _ hp') (fun z => avg s.fresh fun w => F z.val.1 w (pile z.val.2)) =
      avg (select _ _ B.positive) (fun z => avg s.fresh fun w => F z.val.1 w (pile z.val.2)) := by
    subst p
    rfl
  rw [hx' M.p s.prior.symm hn,show bad (sample B.q M.p (Fin m)) B.event = B.missing by rw [← s.prior]; rfl] at hx
  exact hx

def original (F : Z → W → Graph (U ⊕ V) → ℝ) :=
  avg M.prior (fun u => if (M.state u).Hole (s.shape (Sum.inr ())) then
    F (s.drop (M.raw u)) (s.load (M.raw u)) (M.state u).adj else 0)

def inserted (F : Z → W → Graph (U ⊕ V) → ℝ) :=
  avg B.prior fun u => avg s.fresh fun w => (B.state u).growing (s.request w)
    fun G => F (B.raw u) w (Graph.place s.shape (Graph.pin G))

theorem inserted_eq (F : Z → W → Graph (U ⊕ V) → ℝ) :
    s.inserted F = B.draw (fun z v => avg s.fresh fun w => s.refill F z w v) := by
  rw [inserted,Stage.prior,avg_stacked,draw]
  apply congrArg (avg _)
  funext z
  rw [Probe.swap]
  apply congrArg (avg s.fresh)
  funext w
  unfold refill
  let : Nonempty (Pool flip (col (B.left z.val.1) (B.right z.val.1))
      (tally (B.left z.val.1) (B.right z.val.1) (pile z.val.2))) :=
    ⟨⟨(deck _ _).deal _ (compatible _ _),rfl⟩⟩
  rw [fee_eq]
  rfl

theorem compare (h₀ : 0 < q) (hp : ∀ a, q ≤ M.p.w a)
    (band : ∀ z, M.event z → (Band M.p N d (pile (M.left z.1)) ∧
      Band M.p N d (pile (M.right z.1))) ∧ Band M.p n d (pile z.2))
    (t : HoleTariff M.p N n H' (Fintype.card (Fin h)) d η δ)
    (F : Z → W → Graph (U ⊕ V) → ℝ) (hF : ∀ z w G, |F z w G| ≤ 1) :
    |((N:ℝ)/H') * s.original F - s.inserted F| ≤ B.stipend M h q η δ := by
  rw [inserted_eq,stipend]
  have post := s.average h₀ hp (s.refill F) (fun _ _ _ =>
    fee_abs (fun P => P.growing_abs (fun _ => hF _ _ _)))
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ post)
  rw [original,Stage.prior,avg_stacked,← Probe.scale,draw]
  refine (abs_avg_sub _ _ _).trans (le_trans (Probe.mono _ (g:=fun _ => η+2*(h*δ)) ?_)
    (avg_const _ _).le)
  intro x
  have bx := band x.val x.property
  have hx := hole_charge (s.request (s.load x.val.1)) (s.free (s.load x.val.1))
    s.shape (s.agree x.val.1) bx.1.1 bx.1.2 bx.2 t
    (F (s.drop x.val.1) (s.load x.val.1)) (hF _ _)
  let : Nonempty (Pool flip (col (M.left x.val.1) (M.right x.val.1))
      (tally (M.left x.val.1) (M.right x.val.1) (pile x.val.2))) :=
    ⟨⟨(deck _ _).deal _ (compatible _ _),rfl⟩⟩
  rw [fee_eq,Fintype.card_fin] at hx
  exact hx

end Split
end Stage
end Bipartite

end Response.SATGraph
