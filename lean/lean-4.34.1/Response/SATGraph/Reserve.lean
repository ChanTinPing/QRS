module

public import Response.SATGraph.Bulk
public import Response.SATGraph.SocketCode
@[expose] public section

/-!
# Macroscopic reserve, microscopic response

All the bounds in this file are deterministic on the inventory band.
Adding a new word appends its **whole** unsigned histogram to the old
request histogram. At a given side and colour, its new matched edges use
the corresponding fresh sockets plus exactly the opposite-side demand
from the old stock. This identity is not an assertion of independence.
-/

open scoped Classical
open Real Finset Response.Observation Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {A L R U V J I : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V]
    [Fintype J] [Fintype I]

theorem pile_bound (v : I → A) (a : A) : pile v a ≤ Fintype.card I :=
  Fintype.card_subtype_le _

theorem pile_join (u : L → A) (v : R → A) (a : A) :
    pile (Sum.elim u v) a = pile u a + pile v a := by
  simp only [pile_eq,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem pile_congr (u : L → A) (v : R → A) (a : A)
    (e : L ≃ R) (h : ∀ i, v (e i) = u i) :
    pile v a = pile u a := by
  rw [pile_eq,pile_eq,← Equiv.sum_comp e]
  simp only [h]

def OnRecord {S T : Type} [Fintype S] [Fintype T] (c : ℝ)
    (p q : Probe.Law (Record S T)) (b : ℝ) := ShortOrder id c p q b

namespace Bipartite
open Pairing

def tally (l : L → A) (r : R → A) (v : Counts A) :=
  ((deck l r).deal v (compatible l r)).stock

theorem paired_count (l : L → A) (r : R → A) (a : A) (v : Counts A)
    [Fintype A] (h : v a ≤ cap l r a) (b : Bool) :
    tally l r v (b,a) + v a = pile (col l r) (b,a) := by
  have hh := deal_stock l r v b a
  rw [min_eq_right h] at hh
  unfold tally pile
  convert hh using 1
  congr 2; exact Subsingleton.elim _ _

theorem fresh_count (g : J → Bool × A) (s : Bool × A) :
    pile (fun i => (g i).2) s.2 = pile g s + demand flip g s := by
  change _ = _ + pile (fun i => flip (g i)) s
  simp only [pile_eq,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases s with ⟨b,a⟩
  rcases he : g i with ⟨d,c⟩
  cases b <;> cases d <;> by_cases e : c = a <;> simp [flip,e]

variable {l : L → A} {r : R → A} {v : Counts A}
  {l' : U → A} {r' : V → A} (g : J → Bool × A)
  (e : ((L ⊕ R) ⊕ J) ≃ (U ⊕ V))
  (he : ∀ x, col l' r' (e x) = Sum.elim (col l r) g x)

include he

theorem pile_more (s : Bool × A) :
    pile (col l' r') s = pile (col l r) s + pile g s :=
  (pile_congr _ _ _ e he).trans (pile_join _ _ _)

omit he in
theorem pile_false (l : L → A) (r : R → A) (a : A) :
    pile (col l r) (false,a) = pile l a := by
  unfold pile
  convert left_card l r a using 1; congr 2; exact Subsingleton.elim _ _

omit he in
theorem pile_true (l : L → A) (r : R → A) (a : A) :
    pile (col l r) (true,a) = pile r a := by
  unfold pile
  convert right_card l r a using 1; congr 2; exact Subsingleton.elim _ _

theorem cap_more (a : A) : cap l r a ≤ cap l' r' a := by
  have hh (b : Bool) : pile (col l r) (b,a) ≤ pile (col l' r') (b,a) :=
    (pile_more g e he _).symm ▸ Nat.le_add_right _ _
  change min (pile l a) (pile r a) ≤ min (pile l' a) (pile r' a)
  exact min_le_min (by simpa only [pile_false] using hh false)
    (by simpa only [pile_true] using hh true)

def enlarged (v : Counts A) (g : J → Bool × A) := v + pile (fun i => (g i).2)

theorem enough (h : ∀ a, v a + Fintype.card J ≤ cap l r a) (a : A) :
    enlarged v g a ≤ cap l' r' a :=
  (Nat.add_le_add_left (pile_bound _ _) _).trans ((h a).trans (cap_more g e he a))

variable [Fintype A]

theorem stock_add (h : ∀ a, v a + Fintype.card J ≤ cap l r a) (s : Bool × A) :
    demand flip g s + tally l' r' (enlarged v g) s = tally l r v s := by
  rcases s with ⟨b,a⟩
  have ha := paired_count l r a v ((Nat.le_add_right _ _).trans (h a)) b
  have hb := paired_count l' r' a _ (enough g e he h a) b
  rw [pile_more g e he] at hb
  change _ + (v a + pile (fun i => (g i).2) a) = _ at hb
  have hc := fresh_count g (b,a)
  simp only at hc
  omega

omit he in
theorem cap_band {p : Probe.Law A} {N m j : ℕ} {d : ℝ}
    (hl : Band p N d (pile l)) (hr : Band p N d (pile r)) (hv : Band p m d v)
    (hs : ∀ a, 2*d+j ≤ ((N:ℝ)-m)*p.w a) (a : A) :
    v a + j ≤ cap l r a := by
  change v a + j ≤ min (pile l a) (pile r a)
  have h (s : A → ℕ) (h' : Band p N d s) : v a + j ≤ s a := by
    have h₁ := (abs_le.mp (hv a)).2
    have h₂ := (abs_le.mp (h' a)).1
    have h₃ : (v a:ℝ) + j ≤ s a := by linarith [hs a]
    exact_mod_cast h₃
  exact le_min (h _ hl) (h _ hr)

omit he in
theorem tally_band {p : Probe.Law A} {N m j : ℕ} {d : ℝ}
    (hl : Band p N d (pile l)) (hr : Band p N d (pile r)) (hv : Band p m d v)
    (hs : ∀ a, 2*d+j ≤ ((N:ℝ)-m)*p.w a) (s : Bool × A) :
    j ≤ tally l r v s ∧
    |(tally l r v s:ℝ)-((N:ℝ)-m)*p.w s.2| ≤ 2*d := by
  rcases s with ⟨b,a⟩
  have hc := cap_band hl hr hv hs a
  have he' := paired_count l r a v ((Nat.le_add_right _ _).trans hc) b
  have hh : |(pile (col l r) (b,a):ℝ) - N*p.w a| ≤ d := by
    cases b
    · rw [pile_false]; exact hl a
    · rw [pile_true]; exact hr a
  have he'' : (tally l r v (b,a):ℝ) + v a = pile (col l r) (b,a) := by exact_mod_cast he'
  have ht : |(tally l r v (b,a):ℝ)-((N:ℝ)-m)*p.w a| ≤ 2*d := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,
      (abs_le.mp (hv a)).1,(abs_le.mp (hv a)).2]
  refine ⟨?_,ht⟩
  have hh' : (j:ℝ) ≤ tally l r v (b,a) := by linarith [(abs_le.mp ht).1,hs a]
  exact_mod_cast hh'

theorem room (h : ∀ a, v a + Fintype.card J ≤ cap l r a) :
    Nonempty (Pool flip (col l r)
      (fun s => demand flip g s + tally l' r' (enlarged v g) s)) := by
  rw [show (fun s => demand flip g s + tally l' r' (enlarged v g) s) =
      tally l r v from funext (stock_add g e he h)]
  exact ⟨⟨(deck l r).deal v (compatible l r),rfl⟩⟩

theorem small_holes {p : Probe.Law A} {N m : ℕ} {d δ : ℝ}
    (hl : Band p N d (pile l)) (hr : Band p N d (pile r)) (hv : Band p m d v)
    (hs : ∀ a, 2*d+Fintype.card J ≤ ((N:ℝ)-m)*p.w a)
    (hd : 0 ≤ δ)
    (hu : ∀ a, ((N:ℝ)-m)*p.w a + 2*d + Fintype.card J ≤ (N*p.w a-d)*δ)
    (j : J) :
    (tally l' r' (enlarged v g) (g j):ℝ) + Fintype.card J ≤
      pile (Sum.elim (col l r) g) (g j) * δ := by
  have hk := stock_add g e he (cap_band hl hr hv hs) (g j)
  have hp : tally l' r' (enlarged v g) (g j) ≤ tally l r v (g j) := by omega
  have hs' : (tally l r v (g j):ℝ) + Fintype.card J ≤ (N*p.w (g j).2-d)*δ := by
    linarith [(abs_le.mp (tally_band hl hr hv hs (g j)).2).2,hu (g j).2]
  refine (add_le_add (Nat.cast_le.mpr hp) le_rfl).trans (hs'.trans ?_)
  apply mul_le_mul_of_nonneg_right _ hd
  rw [pile_join,Nat.cast_add]
  refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rcases g j with ⟨b,a⟩
  cases b
  · rw [pile_false]; simp only; linarith [(abs_le.mp (hl a)).1]
  · rw [pile_true]; simp only; linarith [(abs_le.mp (hr a)).1]

theorem insertion_band {p : Probe.Law A} {N m : ℕ} {d δ c : ℝ}
    (hl : Band p N d (pile l)) (hr : Band p N d (pile r)) (hv : Band p m d v)
    (hs : ∀ a, 2*d+Fintype.card J ≤ ((N:ℝ)-m)*p.w a)
    (hd : 0 ≤ δ)
    (hu : ∀ a, ((N:ℝ)-m)*p.w a + 2*d + Fintype.card J ≤ (N*p.w a-d)*δ)
    (y : I → Bool) (hc : 0 ≤ c) :
    let _ : Nonempty (Pool flip (col l r)
      (fun s => demand flip g s + ((deck l' r').deal (enlarged v g) (compatible l' r')).stock s)) :=
      room g e he (cap_band hl hr hv hs)
    OnRecord c (Fresh.insertion g e he flip_flip y (deck l' r') (compatible l' r')
      (enlarged v g)) ((deck l' r').output (compatible l' r') y (enlarged v g))
      (Fintype.card J * δ * (Fintype.card J * (8*c))) := by
  let _ : Nonempty (Pool flip (col l r)
      (fun s => demand flip g s + ((deck l' r').deal (enlarged v g) (compatible l' r')).stock s)) :=
      room g e he (cap_band hl hr hv hs)
  refine Fresh.insertion_cost g e he flip_flip y (deck l' r') (compatible l' r') (enlarged v g) ?_ hc
  intro j
  exact small_holes g e he hl hr hv hs hd hu j

end Bipartite

theorem pile_vector [DecidableEq A] {m : ℕ} (s : Fin m → A) :
    vector (List.ofFn s) = pile s := by
  funext a
  rw [pile_eq]
  induction m with
  | zero => simp [vector]
  | succ m ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    simp only [vector,List.map_cons,List.sum_cons,Pi.add_apply] at *
    rw [ih]
    unfold unit
    by_cases e : s 0 = a <;> simp [e]

end Response.SATGraph
