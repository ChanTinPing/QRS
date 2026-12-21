module

public import Response.SATGraph.MarkedStock
public import Response.SATGraph.Stage
@[expose] public section

/-!
# A marked port in a two-sided word

The free letter contributes to total and unmatched inventory but not
to the count offset. Every *other* letter contributes exactly one
request, including those on the opposite side.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Bipartite
open Pairing Response.Observation Response.ERLower

variable {A L R U V J : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V]
    [Fintype J] [Fintype A] {l : L → A} {r : R → A} {v : Counts A}
    {l' : U → A} {r' : V → A} (g : J → Bool × A) (x : Bool × A)
    (e : (((L ⊕ R) ⊕ J) ⊕ Unit) ≃ (U ⊕ V))
    (he : ∀ z, col l' r' (e z) = Sum.elim (Sum.elim (col l r) g) (fun _ : Unit => x) z)

def reserve (l : L → A) (r : R → A) (v : Counts A) (g : J → Bool × A) (s : Bool × A) :=
  tally l r v s - demand flip g s

theorem reserve_enough (h : ∀ a, v a + Fintype.card J ≤ cap l r a) :
    tally l r v = fun s => demand flip g s + reserve l r v g s := by
  funext s
  have hv : v s.2 ≤ cap l r s.2 := le_trans (Nat.le_add_right _ _) (h s.2)
  have hr : cap l r s.2 ≤ pile (col l r) s := by
    rcases s with ⟨b,a⟩
    cases b
    · rw [pile_false]; exact min_le_left _ _
    · rw [pile_true]; exact min_le_right _ _
  have ht : tally l r v s + v s.2 = pile (col l r) s := paired_count l r _ v hv s.1
  have hd : demand flip g s ≤ Fintype.card J := demand_bound _ _ _
  unfold reserve
  have := h s.2
  omega

include he

omit [Fintype A] in
theorem opening_pile (s : Bool × A) :
    pile (col l' r') s = pile (col l r) s + pile g s + pile (fun _ : Unit => x) s := by
  rw [pile_congr _ _ _ e he,pile_join,pile_join]

omit [Fintype A] in
theorem opening_cap (h : ∀ a, v a + Fintype.card J ≤ cap l r a) (a : A) :
    enlarged v g a ≤ cap l' r' a := by
  have hh (b : Bool) : pile (col l r) (b,a) ≤ pile (col l' r') (b,a) := by
    rw [opening_pile g x e he]
    omega
  have hl : cap l r a ≤ cap l' r' a := by
    change min (pile l a) (pile r a) ≤ min (pile l' a) (pile r' a)
    exact min_le_min (by simpa only [pile_false] using hh false)
      (by simpa only [pile_true] using hh true)
  exact (Nat.add_le_add_left (pile_bound _ _) _).trans ((h a).trans hl)

theorem opening_stock (h : ∀ a, v a + Fintype.card J ≤ cap l r a) :
    tally l' r' (enlarged v g) =
      pinnedStock (reserve l r v g) (fun _ : Unit => x) := by
  funext s
  rcases s with ⟨b,a⟩
  have h₁ := paired_count l r a v ((Nat.le_add_right _ _).trans (h a)) b
  have h₂ := paired_count l' r' a _ (opening_cap g x e he h a) b
  rw [opening_pile g x e he] at h₂
  have h₃ := congrFun (reserve_enough g h) (b,a)
  have h₄ := fresh_count g (b,a)
  change _ + (v a + pile (fun i => (g i).2) a) = _ at h₂
  change _ = _ + pile (fun _ : Unit => x) (b,a)
  simp only at h₃ h₄
  omega

theorem opening_bound
    (h : ∀ a, v a + Fintype.card J ≤ cap l r a)
    {δ : ℝ} (hs : ∀ j, (reserve l r v g (g j):ℝ) + Fintype.card J ≤
      pile (Sum.elim (col l r) g) (g j) * δ)
    (γ : ℝ) {η : ℝ} (hγ : |γ * ((tally l' r' (enlarged v g) x:ℝ) /
      pile (col l' r') x) - 1| ≤ η)
    (F : Graph (U ⊕ V) → ℝ) (hf : ∀ G, |F G| ≤ 1) :
    |γ * fee flip (col l' r') (tally l' r' (enlarged v g)) (fun P =>
        if P.Hole (e (Sum.inr ())) then F P.adj else 0) -
      fee flip (col l r) (tally l r v) (fun P =>
        P.growing g (fun G => F (Graph.place e (Graph.pin G))))| ≤
      η + 2*(Fintype.card J * δ) := by
  have hk := opening_stock g x e he h
  rw [hk] at hγ ⊢
  let : Nonempty (Pool flip (col l r) (tally l r v)) :=
    ⟨⟨(deck l r).deal v (compatible l r),rfl⟩⟩
  exact priced_deletion flip_flip g x e he (reserve_enough g h) hs γ hγ F hf

end Bipartite

end Response.SATGraph
