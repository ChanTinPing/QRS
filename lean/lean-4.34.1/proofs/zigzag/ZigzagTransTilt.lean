module

public import ZigzagTransCoordinate
@[expose] public section

/-! The total interpolation error is controlled by the ordinary
two-label sum, the observed hole count and the dirty mass. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

def totalFee (Y : Finset (Label n b)) (r : ℝ) :=
  (expected n b + dirt Y)*Cover.subtotal n b 2 0 + (b.choose 2:ℝ)*r*expected n b +
    (Zigzag.holes Y).card * Uniform.intensity n b

theorem fee_nn {r : ℝ} (hr : 0 ≤ r) (Y : Finset (Label n b)) (s : Label n b) :
    0 ≤ fee Y r s := by
  unfold fee
  have := fair_pos b
  have := row_nn Y s
  split <;> positivity

theorem all_fair (n b : ℕ) : ∑ _s : Label n b, fair b = expected n b := by
  rw [sum_const,card_univ,nsmul_eq_mul,fair,mul_one_div,expected]
  congr 2
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

theorem tilt_fee_total (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (hb : 2 ≤ b) (hn : b ≤ n) (Y : Finset (Label n b)) (r : ℝ) :
    ∑ s, fee Y r s ≤ totalFee Y r := by
  have ef := all_fair n b
  have h := rows g he Y univ
  rw [sum_const,nsmul_eq_mul] at ef
  rw [ef] at h
  simp only [fee,sum_add_distrib,totalFee]
  refine add_le_add (add_le_add h ?_) ?_
  · rw [← mul_sum,all_fair]
  rw [← total_count hb hn (holes_pairs Y),sum_div]
  apply sum_le_sum
  intro s _
  unfold countPair
  split
  · positivity
  rename_i h'
  have pos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h')
  exact div_le_div_of_nonneg_right (by exact_mod_cast pos) (by positivity)

theorem observed_nz (G : Graph n) (b : ℕ) (s : Label n b) (h : s ∈ pending (seen G b)) :
    (req (Zigzag.holes (seen G b)) s).Nonempty := by
  have clear : Disjoint G.val (Zigzag.holes (seen G b)) := (alive _ _).mp Subset.rfl
  by_contra! e
  have hsub := sdiff_eq_empty_iff_subset.mp e
  exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,clear.mono_right hsub⟩)

def tiltCost (Y : Finset (Label n b)) (r : ℝ) :=
  let κ := Uniform.intensity n b
  let Q : ℝ := b.choose 2
  r*(3*(Q*totalFee Y r + (ER.pairs n).card*(2*κ^2) + 3*Q*dirt Y) +
    (ER.pairs n).card*(2*r*κ))

theorem tilt (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (hb : 2 ≤ b) (hn : b ≤ n) (small : Uniform.intensity n b ≤ 1/2) (G : Graph n)
    {t : EdgeField n} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r) :
    |log (avoid (seen G b) ∅ t)-log (avoid (seen G b) ∅ (fun _ => 0))-
      (∑ e ∈ ER.pairs n, t e)*Uniform.intensity n b/2| ≤ tiltCost (seen G b) r := by
  let Y := seen G b
  let κ := Uniform.intensity n b
  let d (e) := ∑ s ∈ incident n b e, fee Y r s
  let z (e) := ∑ s ∈ incident n b e, dirty Y s
  have hk : 0 ≤ κ := by unfold κ Uniform.intensity expected; positivity
  have dn (e) : 0 ≤ d e := sum_nonneg fun _ _ => fee_nn hr _ _
  have zn (e) : 0 ≤ z e := sum_nonneg fun _ _ => dirty_nn _ _
  have h := all_tilt (req (Zigzag.holes Y)) (pending Y) (clean Y)
    (fun _ => sdiff_subset.trans (inside_subset _)) (observed_nz G b) (fun e _ => clean_subset _ e)
    nn (fun e => (lim e).trans hr') hk small (fun e _ => dn e) (fun e _ => zn e)
    (fun _ hp hq _ h => coordinate_high hb hn hp (fun y => (hq y).trans (lim y)) h Y)
    (fun _ hp hq _ h => coordinate_low hb hn hr hp (fun y => (hq y).trans (lim y)) h Y)
  simp only [avoid,empty_union,sum_mul,sum_div]
  refine h.trans ?_
  have pe (e) : toll κ (t e) (d e) (z e) ≤ r*(3*(d e+2*κ^2+3*z e)+2*r*κ) := by
    exact mul_le_mul (lim e)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (lim e) (by norm_num)) hk))
      (by have := dn e; have := zn e; have := nn e; positivity) hr
  refine le_trans (sum_le_sum fun e _ => pe e) ?_
  simp only [← mul_sum,sum_add_distrib,d,z,incident_total,sum_const,nsmul_eq_mul,tiltCost,
    Hazard.dirt,κ,mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left (tilt_fee_total g he hb hn Y r)
    (show 0 ≤ r * (b.choose 2:ℝ) by positivity)]
#print axioms tilt

end Response.Zigzag.Replica.FibreRepair.Transition
end
