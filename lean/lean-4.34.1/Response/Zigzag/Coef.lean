module

public import Response.Zigzag.Opt
public import Response.Zigzag.Ball
@[expose] public section
open Real Finset Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b : ℕ} {K : ℝ}
def weight (K : ℝ) (T : Finset (Label n b)) :=
  if apart T ∧ fits n b T.card then termWeight n b K T.card else 0

theorem positive (K : ℝ) : 0 < weight K (∅ : Finset (Label n b)) := by
  have hh : apart (∅ : Finset (Label n b)) := by simp [apart]
  rw [weight,ite_eq_left ⟨hh,by simp [fits]⟩]
  exact exp_pos _

theorem valid (K : ℝ) (T : Finset (Label n b)) : 0 ≤ weight K T := by
  unfold weight; split
  · exact (exp_pos _).le
  exact le_rfl

theorem feasible {T : Finset (Label n b)} (h : weight K T ≠ 0) :
    apart T ∧ fits n b T.card := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem add_ok {T : Finset (Label n b)} (h : apart T)
    {i : Label n b} (he : Disjoint i.val (used T)) : apart (insert i T) := by
  have ht (j) (hj : j ∈ T) : Disjoint i.val j.val :=
    he.mono_right (fun x hx => mem_biUnion.mpr ⟨j,hj,hx⟩)
  intro j hj k hk hn
  rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
  · contradiction
  · exact ht _ hk'
  · exact (ht _ hj').symm
  exact h _ hj' _ hk' hn

theorem insertion (h : Bracket n b K) {T : Finset (Label n b)}
    (ht : weight K T ≠ 0) (hc : fits n b (T.card+1)) {i : Label n b} (hi : i ∉ T)
    (he : Disjoint i.val (used T)) :
    price n b * weight K T ≤ weight K (insert i T) := by
  rw [weight,ite_eq_left (feasible ht),weight,card_insert_of_notMem hi,
    ite_eq_left ⟨add_ok (feasible ht).1 he,hc⟩]
  exact term_ratio h hc

variable {u j : ℕ → ℕ} {k : ℕ → ℝ}
theorem weights (h : Peak u j) (hk : ∀ᶠ i in atTop, Bracket (u i) (j i) (k i)) :
    Weights u j (fun i => weight (k i)) := by
  constructor
  · exact Eventually.of_forall fun _ => ⟨positive _,valid _,fun _ ht => (feasible ht).1⟩
  intro s hs
  let r i := price (u i) (j i)
  have hr : OrderAt u r 0 := rate h
  refine ⟨fun i => r i / (r i + 1),?_,?_⟩
  · simpa using hr.div (hr.add (OrderAt.fixed h.large zero_lt_one) h.large)
  filter_upwards [hk,hr.pos,(OrderAt.base h.large).pos,
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/20))] with i hb hp hu hi
  refine ⟨(div_le_one (by linarith)).mpr (by linarith),?_⟩
  intro T hT hw a ha he
  have hf : fits (u i) (j i) (T.card+1) := by
    have hx : 20 * s i * j i ≤ u i := by
      rw [div_lt_iff₀ hu] at hi
      exact_mod_cast (show (20:ℝ) * s i * j i ≤ u i by linarith)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 hT)).trans hx
  exact le_trans (mul_le_mul_of_nonneg_right (div_le_self hp.le (by linarith))
    (valid _ _)) (insertion hb hw hf ha he)
end Response.Zigzag.Tilt
