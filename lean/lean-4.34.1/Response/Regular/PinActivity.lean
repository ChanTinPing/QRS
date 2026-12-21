module

public import Response.Regular.ActiveBound
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p z : ℝ}

theorem input_line {T : Labels C → Labels C → ℝ} (nt : ∀ a b, 0 ≤ T a b)
    (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (lo : 0 ≤ z) (hi : z ≤ 1) (a : Labels C) (l : Option C → Labels C)
    (s t : Bool) {U W : ℝ}
    (base : (∑ j, letterBase p a (l j)) ≤ U)
    (test : (∑ j, letterBase p (mask a (s,t)) (l j) * T (mask a (s,t)) (l j)) ≤ W) :
    (∑ j, |starInput p T a z (l j) s t|) ≤ U+4*W := by
  let m := mask a (s,t)
  have e (b : Labels C) :
      |starInput p T a z b s t| ≤ letterBase p a b + 4*(letterBase p m b * T m b) := by
    obtain ⟨u,v⟩ := masked_base hp hl small a b s t
    have h := mul_nonneg u (nt m b)
    have g : starInput p T a z b s t = (1-z)*letterBase p a b + z*(letterBase p a b*T m b) := by
      unfold starInput slotShift m
      ring
    rw [g,abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hi) u) (mul_nonneg lo h))]
    change letterBase p a b ≤ 4 * letterBase p m b at v
    linarith only [mul_nonneg lo u,mul_le_of_le_one_left h hi,mul_le_mul_of_nonneg_right v (nt m b)]
  refine (Finset.sum_le_sum fun i _ => e (l i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add base (mul_le_mul_of_nonneg_left test (by norm_num))

theorem pin_activity {T : Labels C → Labels C → ℝ} (nt : ∀ a b, 0 ≤ T a b)
    (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (lo : 0 ≤ z) (hi : z ≤ 1) (a : Labels C)
    {U W : ℝ} (base : ∀ i : C,
      (∑ j, letterBase p a (some i,j)) ≤ U ∧ (∑ j, letterBase p a (j,some i)) ≤ U)
    (test : TestCaps T (tensor (q p (Fintype.card C)) p) (pairPort p) W)
    {I J : Finset (Option C)} (u : I ∈ starSets a.1) (v : J ∈ starSets a.2) :
    pinActive p T a z I J ≤ ((I.card+J.card:ℕ):ℝ)*(4*(U+4*W)) := by
  apply active_bound
  intro s t
  constructor
  · intro i h
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ((star_set_bounds _ u).1 h))
    exact input_line nt hp hl small lo hi a (fun j => (some b,j)) s t (base b).1
      (test.2 (mask a (s,t)) b).1
  · intro j h
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ((star_set_bounds _ v).1 h))
    exact input_line nt hp hl small lo hi a (fun i => (i,some b)) s t (base b).2
      (test.2 (mask a (s,t)) b).2

end Response.Regular
