module

public import ZigzagRepairNextHighEvent
@[expose] public section

/-! Above phase one half, match the positive and negative tests on the
same bracket and use the menu inversion to locate the chromatic number. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}
open MenuAnchor
variable {u A B : ℕ → ℕ} {δ d ζ v t ε : ℝ} {a r : ℕ}

theorem high_comparison (h : Peak u A δ) (hb : Peak u B (1+δ))
    (hab : ∀ᶠ i in atTop, A i = B i+1) (hd : 1/2 < δ) (hd' : δ < 1) :
    Menu.Comparison u A B δ := by
  obtain ⟨v,hv,hv'⟩ := exists_between
    (show max 0.18 ((1-δ)/2) < δ/2 from max_lt (by linarith) (by linarith))
  obtain ⟨t,ht,ht'⟩ := exists_between hv'
  obtain ⟨low,err⟩ := max_lt_iff.mp hv
  let d := δ+(1-δ)/4
  have hr : max δ (1-δ) < d := by unfold d; exact max_lt (by linarith) (by linarith)
  have hd1 : d < 1 := by unfold d; linarith
  have margin : d-δ < v := by unfold d; linarith
  have test : t < zig δ := by unfold zig; rw [max_eq_left (by linarith : 1-δ ≤ δ)]; exact ht'
  have good := high_event h hb hab hd hd' hr hd1 low (by linarith) (by linarith) margin ht
  have bad := Laplace.window h hb hab (by linarith) hd' hr hd1 (show d-δ < t by linarith) test
  refine MenuAnchor.comparison h hb (by linarith) hd' hr hd1 (by linarith) test ?_ bad good
  have sm := ((OrderAt.base h.large).power v).smaller ((OrderAt.base h.large).power t)
    h.large (by linarith)
  filter_upwards [sm] with i hi
  exact (Nat.floor_le (by positivity)).trans hi.le

#print axioms high_comparison
end Response.Zigzag.Replica.Profile