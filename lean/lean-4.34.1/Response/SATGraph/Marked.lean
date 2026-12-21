module

public import Response.SATGraph.Stabilizer
@[expose] public section

/-! # Conditional pairing tests at marked sockets -/

open scoped Classical
open Finset Response.SATGraph.Shuffle Response.ER Response.ER.Probe Response.Observation
noncomputable section
namespace Response.SATGraph.Pairing

variable {S A : Type} {rev : A → A} {w : S → A}

def incidence (P : Pairing rev w) (u : S × S) : Bool := decide (P.adj u.1 u.2)

def tally (P : Pairing rev w) (i : S) (c : ℝ) (z : S × S) :=
  (if z = (i,P.mate i) then c else 0) +
  (if z = (P.mate i,i) then c else 0)

theorem tally_nonneg (P : Pairing rev w) (i : S) {c : ℝ} (hc : 0 ≤ c) (z : S × S) :
    0 ≤ P.tally i c z := by
  unfold tally; split_ifs <;> linarith

theorem tally_hit (P : Pairing rev w) (i : S) {c : ℝ} (hc : 0 ≤ c) {z : S × S}
    (ha : P.adj z.1 z.2) (h : z.1 = i ∨ z.2 = i) : c ≤ P.tally i c z := by
  unfold tally
  rcases h with rfl|rfl
  · rw [P.mate_of_adj ha,Prod.mk.eta,ite_eq_left rfl]
    split <;> linarith
  · rw [P.mate_of_adj (P.symm ha),Prod.mk.eta,ite_eq_left rfl]
    split <;> linarith

theorem tally_base (P : Pairing rev w) (i j : S) {c : ℝ} (hc : 0 ≤ c) {z : S × S}
    (ha : P.adj z.1 z.2) (h : (z.1 = i ∨ z.2 = i) ∨ z.1 = j ∨ z.2 = j) :
    c ≤ P.tally i c z + P.tally j c z := by
  rcases h with hi|hj
  · exact le_add_of_le_of_nonneg (P.tally_hit i hc ha hi) (P.tally_nonneg j hc z)
  · exact le_add_of_nonneg_of_le (P.tally_nonneg i hc z) (P.tally_hit j hc ha hj)

theorem tally_swap (P : Pairing rev w) {i j : S} (h : w i = w j) {c : ℝ} (hc : 0 ≤ c)
    (z : S × S) :
    let Q := P.relabel (exchange h)
    charge c (Q.incidence z) (P.incidence z) ≤
      (P.tally i c z + P.tally j c z) + (Q.tally i c z + Q.tally j c z) := by
  intro Q
  have hp := add_nonneg (P.tally_nonneg i hc z) (P.tally_nonneg j hc z)
  have hq := add_nonneg (Q.tally_nonneg i hc z) (Q.tally_nonneg j hc z)
  unfold charge
  split
  · exact add_nonneg hp hq
  rename_i hd
  have ht : (z.1 = i ∨ z.2 = i) ∨ z.1 = j ∨ z.2 = j := by
    by_contra! hbad
    apply hd
    unfold incidence
    change decide (P.adj ((Equiv.swap i j) z.1) ((Equiv.swap i j) z.2)) = _
    simp only [Equiv.swap_apply_of_ne_of_ne hbad.1.1 hbad.2.1,
      Equiv.swap_apply_of_ne_of_ne hbad.1.2 hbad.2.2]
  by_cases ha : P.adj z.1 z.2
  · exact le_add_of_le_of_nonneg (P.tally_base i j hc ha ht) hq
  have hb : Q.adj z.1 z.2 := by by_contra hn; simp [incidence, ha,hn] at hd
  exact le_add_of_nonneg_of_le hp (Q.tally_base i j hc hb ht)

variable [Fintype S]

theorem exchange_distance (P : Pairing rev w) {i j : S} (h : w i = w j)
    {c : ℝ} (hc : 0 ≤ c) :
    distance id c (P.relabel (exchange h)).incidence P.incidence ≤ 8*c := by
  unfold distance
  apply (sum_le_sum (fun z _ => P.tally_swap h hc z)).trans
  simp only [tally,sum_add_distrib]
  simp
  linarith

variable [Fintype A] {k : A → ℕ}

def orbit (hr : Function.Involutive rev) : Orbit w (Pool rev w k) where
  act g := {
    toFun P := ⟨P.val.relabel g,(P.val.relabel_stock g).trans P.property⟩
    invFun P := ⟨P.val.relabel (undo g),(P.val.relabel_stock _).trans P.property⟩
    left_inv P := by
      apply Subtype.ext; apply Pairing.ext
      intro x y; simp [relabel,undo]
    right_inv P := by
      apply Subtype.ext; apply Pairing.ext
      intro x y; simp [relabel,undo] }
  mul _ _ _ := rfl
  reach P Q := by
    obtain ⟨g,hg⟩ := P.val.transport Q.val hr (P.property.trans Q.property.symm)
    exact ⟨g,Subtype.ext hg⟩

variable [Nonempty (Pool rev w k)]

/-- Event-local physical change estimate. The test can include any
additional metadata fixed by this individual shuffle experiment. -/
theorem conditioned (hr : Function.Involutive rev) (v : Finset S)
    (E : Pairing rev w → Prop) [DecidablePred E] [Nonempty {P : Pool rev w k // E P.val}]
    (hinv : ∀ g : Stab w v, ∀ P : Pairing rev w, E P ↔ E (P.relabel g.val))
    {f : Pairing rev w → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ P Q, f P ≤ f Q + distance id c P.incidence Q.incidence) :
    avg (uniform {P : Pool rev w k // E P.val}) (fun P => f P.val.val) ≤
      avg (uniform (Pool rev w k)) (fun P => f P.val) +
      avg (uniform (Pool rev w k)) (fun P => if E P.val then 0 else 1) * (v.card*(8*c)) := by
  let ρ : Orbit w (Pool rev w k) := orbit hr
  have hs : ρ.Step (fun P => f P.val) (8*c) := by
    intro P i j h
    exact (hf (P.val.relabel (exchange h)) P.val).trans (add_le_add_right
      (P.val.exchange_distance h hc) _)
  exact ρ.conditioned v (fun P => E P.val) hs (fun g P => hinv g P.val)

end Response.SATGraph.Pairing
