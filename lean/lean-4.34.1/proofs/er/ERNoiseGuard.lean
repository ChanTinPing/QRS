module

public import ERNoiseDeck
@[expose] public section

/-! The auxiliary deck agrees with the actual uniform order when a
prefix can accommodate any suffix. At a failed inventory it costs
at most the diameter of the graph test. -/
noncomputable section
namespace Response.ERLower.Noise
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open Response.Observation
open scoped Classical

variable {A S X Y : Type} [Fintype A] [Fintype S] [Fintype X] [Fintype Y]
    {m h : ℕ} {rev : A → A} (hr : Function.Involutive rev) (w : S → A)

omit [Fintype A] [Fintype X] [Fintype Y] in
theorem room (r : Fin m → A) (s : Fin h → A)
    (buf : ∀ a, demand rev (asks rev r) a + 2*h ≤ (blank rev w).stock a) :
    Nonempty (BlankOrder rev w (Sum.elim r s)) := by
  apply ((blank rev w).has_attachment _).mpr
  intro a
  have eq : demand rev (asks rev (Sum.elim r s)) a =
      demand rev (asks rev r) a + demand rev (asks rev s) a := by
    unfold demand Requests
    rw [Fintype.card_subtype,Fintype.card_subtype,Fintype.card_subtype]
    rw [card_filter,card_filter,card_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,
      Fintype.sum_prod_type,Fintype.sum_sum_type]
    rfl
  have sub : demand rev (asks rev s) a ≤ 2*h := by
    refine (Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective
        (Subtype.val : Requests rev (asks rev s) a → Fin h × Bool))).trans ?_
    simp [mul_comm]
  rw [eq]
  exact (Nat.add_le_add_left sub _).trans (buf a)

omit [Fintype A] [Fintype X] [Fintype Y] in
theorem diameter {c : ℝ} (hc : 0 ≤ c) {f : Graph S → ℝ} (short : ShortGraph c f)
    (g g' : Graph S) : f g ≤ f g' + (Fintype.card S:ℝ)^2*c := by
  refine (short _ _).trans (add_le_add le_rfl ?_)
  unfold distance
  refine (sum_le_sum (g:=fun _ => c) (fun _ _ => ?_)).trans_eq ?_
  · unfold charge
    split
    · exact hc
    exact le_rfl
  simp [sq]

omit [Fintype A] [Fintype S] in
theorem compare_averages (p : Probe.Law X) (q : Probe.Law Y)
    {f : X → ℝ} {g : Y → ℝ} {b : ℝ} (h : ∀ x y, f x ≤ g y + b) :
    avg p f ≤ avg q g + b := by
  refine (Probe.mono p (g:=fun _ => avg q g + b) fun x => ?_).trans_eq (avg_const _ _)
  rw [← avg_const q (f x),← avg_const q b,← Probe.add]
  exact Probe.mono _ (h x)

omit [Fintype X] [Fintype Y] in
theorem fallback {c : ℝ} (hc : 0 ≤ c) {f : Graph S → ℝ} (short : ShortGraph c f)
    (r : Fin m → A) (s : Fin h → A) :
    |orderRead hr w (Sum.elim r s) f -
      read hr w f (singleCounts (Sum.elim r s))| ≤ (Fintype.card S:ℝ)^2*c := by
  by_cases ok : Nonempty (BlankOrder rev w (Sum.elim r s))
  · rw [exact_read hr w _ ok,sub_self,abs_zero]
    positivity
  rw [orderRead,dite_eq_right ok,read,deckValue,abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    rw [← avg_const (uniform (Shuffle w)) (f _),
      ← avg_const (uniform (Shuffle w)) ((Fintype.card S:ℝ)^2*c),← Probe.add]
    exact Probe.mono _ fun _ => diameter hc short _ _
  rw [sub_le_iff_le_add']
  exact (Probe.mono _ (g:=fun _ => f (blank rev w).adj + (Fintype.card S:ℝ)^2*c)
    fun _ => diameter hc short _ _).trans_eq (avg_const _ _)

#print axioms fallback
end Response.ERLower.Noise
