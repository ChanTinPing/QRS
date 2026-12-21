module

public import ZigzagMenuPiece
public import ZigzagRepairNextHighComparison
public import ZigzagProfileResult
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

theorem middle_comparison (h : Peak u A δ) (hb : Peak u B (1+δ))
    (hab : ∀ᶠ i in atTop, A i = B i+1)
    (lo : 1/3 < δ) (hi : δ ≤ 1/2) : Menu.Comparison u A B δ := by
  have h' : Peak u (fun i => B i+1) δ := by
    refine ⟨h.large,h.size.congr' ?_,h.amount.cong ?_⟩
    · filter_upwards [hab] with i he;rw [he]
    filter_upwards [hab] with i he;rw [he]
  have hz : zig δ = (1-δ)/2 := by unfold zig;rw [max_eq_right (by linarith : δ ≤ 1-δ)]
  obtain ⟨d,hd,hd'⟩ := exists_between (show max δ (1-δ) < (1+δ)/2 by
    exact max_lt (by linarith) (by linarith))
  obtain ⟨t,ht,ht'⟩ := exists_between hd'
  obtain ⟨w,hw,hw'⟩ := exists_between (show max (d-δ) 0.1 < zig δ by
    exact max_lt (by linarith) (by linarith))
  obtain ⟨hw₁,hw₂⟩ := max_lt_iff.mp hw
  let R i := ⌊(u i:ℝ)^w⌋₊
  have hn := OrderAt.base h.large
  have hD : OrderAt u (fun i => (u i:ℝ)^w) w := by simpa using hn.power w
  have hr : OrderAt u (fun i => (R i:ℝ)+1) w := by
    have hU := hD.add (OrderAt.fixed h.large zero_lt_one) h.large
    rw [max_eq_left (by linarith : 0 ≤ w)] at hU
    exact Root.sandwich_order hD hU h.large (Eventually.of_forall fun i =>
      ⟨(Nat.lt_floor_add_one _).le,add_le_add_left (Nat.floor_le (by positivity)) _⟩)
  refine reduce_positive (r:=R) h hb hab lo (by linarith) hd (by linarith) hw₁ hw'
    (Eventually.of_forall fun _ => Nat.floor_le (by positivity)) ?_
  intro ε ep
  refine cover_misses h hb lo hi ep ?_
  intro z
  refine rare.sub (one_band h' hb hr (by linarith) lo hi hd ht ht' hw₁ hw₂ hw' ep z) ?_
  filter_upwards [hab] with i hi'
  rw [hi']

theorem comparison_all : MenuComparison := by
  intro u hu p hp ht
  have h := High.peak hu ht
  have hb := peak_previous hu ht
  have hab : ∀ᶠ i in atTop, (cap ∘ u) i = cap (u i)-1+1 := by
    filter_upwards [h.big.eventually (eventually_ge_atTop 1)] with i hi
    exact (Nat.sub_add_cancel (by exact_mod_cast hi : 1 ≤ cap (u i))).symm
  rcases le_or_gt p (1/2) with hl|hl
  · exact middle_comparison h hb hab hp.1 hl
  exact high_comparison h hb hab hl hp.2

#print axioms middle_comparison
#print axioms comparison_all
end Response.Zigzag.Replica.MenuAnchor
