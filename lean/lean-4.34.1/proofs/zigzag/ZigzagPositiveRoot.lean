module

public import Response.Zigzag.Pruning
public import Response.Zigzag.Conditional
@[expose] public section

/-! The integer budget just to the right of the root is observable from the
whole b-layer. Its deviation can therefore be averaged over the exact
fibres even though the budget depends on the graph. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Residue

variable {n b m r : ℕ} {t ε : ℝ} {G : Graph n}

def upper (b m : ℕ) (t : ℝ) (G : Graph n) := ⌈Root.root b m G + t⌉₊

theorem right_of_root (hn : 0 < n) (hb : 50 ≤ b) {t : ℝ}
    (ht : 0 ≤ t) (h : 4*(t+1)*(b:ℝ)^2 ≤ n) (hg : Root.valid b m G)
    (hm : 20*m*(b+1) ≤ n) (hs : Mixed.steep n b) :
    Tilt.narrow n b (upper b m t G) ∧ t ≤ Tilt.mixed b m (upper b m t G) G := by
  have hp := (Root.fits_Icc hn hb hg.1).1.pos
  have hl : Root.root b m G + t ≤ (upper b m t G : ℝ) := Nat.le_ceil _
  have hu : (upper b m t G:ℝ) < Root.root b m G + t + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hk := safe hn hb ht h hg (K := upper b m t G)
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  have he := Root.mixed_rise (Root.fits_Icc hn hb hg.1) hk hs hm (by linarith) G
  exact ⟨hk,by linarith [hg.2.1]⟩

theorem upper_eq (hb : 2 ≤ b) {G H : Graph n} (he : seen G b = seen H b) :
    upper b m t G = upper b m t H := by
  unfold upper
  rw [root_eq hb he]

def overshoot (b m r : ℕ) (t : ℝ) (eligible : Graph n → Prop) (G : Graph n) :=
  eligible G ∧ upper b m t G+r < chi G

/-- Average the exact fibre error bounds at the observation-dependent
colour budget. This uses no union bound over colour budgets, or
condition on an event referring to the successful colouring. -/
theorem upper_marginal (eligible : Graph n → Prop) (hb : 2 ≤ b) (hε : 0 ≤ ε)
    (h : ∀ G : Graph n, eligible G →
      (((fibre (seen G b)).filter (fun H => upper b m t G+r < chi H)).card : ℝ) ≤
        (fibre (seen G b)).card * ε) :
    ((univ.filter (overshoot b m r t eligible)).card : ℝ) ≤
      Fintype.card (Graph n) * ε := by
  refine marginal (b := b) (overshoot b m r t eligible) hε ?_
  intro G hG
  refine le_trans ?_ (h G hG.1)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro H hH
  obtain ⟨hh,ho⟩ := mem_filter.mp hH
  have hr := ho.2
  have he := upper_eq (m := m) (t := t) hb (mem_filter.mp hh).2
  exact mem_filter.mpr ⟨hh, by rw [← he]; exact hr⟩

/-- The positive side begins with a genuine large weight after the exact
close-hull pruning already verified in Pruning. At the adaptive integer
budget, the unit slope alone suffices to leave a positive margin. -/
theorem upper_retained {G : Graph n} (hn : 0 < n) (hb : 50 ≤ b)
    (ht : 0 ≤ t) (ht' : 4*(t+1)*(b:ℝ)^2 ≤ n) (hg : Root.valid b m G)
    (hm : 20*m*(b+1) ≤ n) (hs : Mixed.steep n b) {W : ℝ}
    (hG : G ∉ Large.expunge n b m W) :
    t-W < value (Tilt.mix b (upper b m t G) m G) (Large.robust G b) := by
  obtain ⟨hk, hprice⟩ := right_of_root hn hb ht ht' hg hm hs
  have hC : Tilt.mixed b m (upper b m t G) G -
      value (Tilt.mix b (upper b m t G) m G) (Large.robust G b) < W := by
    by_contra! hbad
    exact hG (mem_filter.mpr ⟨mem_univ _, ⟨_,hk,hbad⟩⟩)
  linarith

#print axioms upper_retained
#print axioms upper_marginal
end Response.Zigzag.Replica.Residue
