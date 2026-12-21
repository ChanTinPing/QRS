module

public import ZigzagPosMomLedgerRates
@[expose] public section

/-! The same sufficiently late window works for all actual placements. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

variable {N B : ℕ → ℕ} (h : Peak N B (4/3))
include h

set_option maxHeartbeats 750000 in
theorem excessCap_rate {p : ℝ} {m : ℕ → ℝ} (hm : OrderAt N m p) :
    OrderAt N (fun i => excessCap (N i) (B i) (m i)) (max (-0.1) (max 0.4 p - 1)) := by
  have x := OrderAt.base h.large
  have two := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have four := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have u := (two.mul (x.mul (h.small.nat 2))).add (x.power 1.35) h.large
  have f := (fieldCap_rate h).add (two.mul (principalCap_rate h)) h.large
  have a := f.add (two.mul (u.mul (two.mul (risk_rate h)))) h.large
  have b := a.add (four.mul (x.power (-0.1))) h.large
  have q := b.add (starCap_rate h hm) h.large
  convert q using 1 <;> first | rfl | (congr 1; norm_num [max_def])

set_option maxHeartbeats 850000 in
theorem conditions_window (hp : 0 < η) :
    ∀ᶠ i in atTop, Conditions (N i) (B i) η := by
  have x := OrderAt.base h.large
  have two := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have four := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have eight := OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)
  have r := x.power (-0.95)
  have one := OrderAt.fixed h.large zero_lt_one
  have a := h.small.mul (x.power 0.445)
  have b := two.mul (x.mul (h.small.nat 2))
  have f := deficitCap_rate h
  have cost := ((four.mul (four.mul ((h.small.nat 2).div x))).mul eight).smaller r h.large (by norm_num)
  have d := ((x.nat 2).mul (r.nat 2))
  have t := ((r.mul (a.add (x.power 0.4) h.large)).add (a.mul (coef_rate h)) h.large)
  have s := ((((t.add f h.large).add f h.large).add (excessCap_rate h a) h.large)).smaller
    (OrderAt.fixed h.large hp) h.large (by norm_num [max_def])
  have t' := d.add (b.mul (coef_rate h)) h.large
  have big := (((t'.add f h.large).add f h.large).add (excessCap_rate h b) h.large).smaller
    (x.power 0.35) h.large (by norm_num [max_def])
  have l := (((d.add f h.large).add ((x.mul x).mul (two.div h.dyadic)) h.large).add
    (x.power 0.2) h.large).smaller (x.power 0.21) h.large (by norm_num [max_def])
  have add := OrderAt.fixed h.large (show 0 < |log η| + 1 by positivity)
  have cut := ((f.add (excessCap_rate h a) h.large).add add h.large).smaller
    (x.power 0.2) h.large (by norm_num [max_def])
  filter_upwards [peak_geometry h,r.smaller one h.large (by norm_num),cost,
      (x.power (-0.1)).smaller one h.large (by norm_num),s,big,l,cut]
    with i geom r' cost' cheap short wide long tail
  refine ⟨geom.2.1,geom.2.2.1.le,r'.le,cost'.le,cheap,short.le,wide.le,long.le,hp,?_⟩
  refine le_trans ?_ tail.le
  rw [sub_eq_add_neg]
  exact add_le_add le_rfl ((neg_le_abs _).trans (le_add_of_nonneg_right zero_le_one))

#print axioms conditions_window

end Response.Zigzag.Replica.FibreRepair.Transition
