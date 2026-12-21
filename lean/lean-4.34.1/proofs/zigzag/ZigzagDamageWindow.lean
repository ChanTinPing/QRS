module

public import ZigzagPlacementWindow
public import ZigzagDamageMass
@[expose] public section

/-! The numerical envelope in the repair damage estimate has a power
saving on every sufficiently large residual set, outside one rare set
of observed label families. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem damageEnvelope_window_fraction {u b : ℕ → ℕ} {a v ρ d : ℝ} (h : Peak u b a)
    (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hρ : (1/2:ℝ) ≤ ρ) (hd : 0 ≤ d) (hd' : d ≤ 1/5)
    (cost : -(29/10:ℝ) * log ρ ≤ d) (hv : max (a-1) d < v) :
    rare (u:=u) fun i => univ.filter (fun G : Graph (u i) =>
      ∃ (V : Block (u i)) (P : Finset (Block (u i))) (k : ℕ),
        P ∈ parts V (b i) k ∧ ρ*u i ≤ ((V.card-b i:ℕ):ℝ) ∧
        (u i:ℝ)^v < damageEnvelope (seen G (b i)) V P) := by
  let g := max (-1:ℝ) (d-a)
  let s := min (1/10:ℝ) ((v - max (a-1) d)/4)
  have hs : 0 < s := lt_min (by norm_num) (by linarith)
  have hgs : g+s < 0 := by
    have sg : s ≤ (1/10:ℝ) := min_le_left _ _
    have he : g ≤ -(4/5:ℝ) := max_le (by norm_num) (by linarith)
    linarith
  have hsum : g+s+(a+s) < v := by
    have sg : s ≤ (v - max (a-1) d)/4 := min_le_right _ _
    have eq : g+a = max (a-1) d := by
      unfold g
      rw [← max_add_add_right, show -1+a = a-1 by ring,
        show d-a+a = d by ring]
    linarith
  let w i := (u i:ℝ)^(g+s)
  let z i := (u i:ℝ)^(a+s)
  have base := OrderAt.base h.large
  have hw : OrderAt u w (g+s) := by simpa only [w,mul_one] using base.power (g+s)
  have hz : OrderAt u z (a+s) := by simpa only [z,mul_one] using base.power (a+s)
  have small := (hw.zero h.large hgs).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have budget := ((((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 4)).mul (h.small.nat 2)).mul hw).mul
    hz).smaller (base.power v) h.large (by simpa only [mul_zero,add_zero,zero_add,mul_one] using hsum)
  refine rare.sub (holeMass_tail h ha ha' hs) ?_
  filter_upwards [placementActivity_window_fraction h hs hρ hd cost, small, budget,
    h.large.eventually (eventually_gt_atTop 0)] with i activity tiny total pos G hg
  obtain ⟨V,P,k,hp,large,bad⟩ := (mem_filter.mp hg).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! hY
  change holeMass (seen G (b i)) ≤ z i at hY
  have enough : b i < V.card := by
    have hp : (0:ℝ) < ρ*u i := mul_pos ((by norm_num : (0:ℝ) < 1/2).trans_le hρ) (by positivity)
    exact Nat.lt_of_sub_pos (by exact_mod_cast hp.trans_le large)
  have hA (t : Label (u i) (b i)) : placementActivity V t.val P ≤ w i :=
    activity V t.val P k hp large (mem_powersetCard.mp t.property).2
  have bound := damageEnvelope_le (seen G (b i)) hp enough tiny.le hA
  have choose : ((b i).choose 2:ℝ) ≤ (b i:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow (b i) 2
  have hW : 0 ≤ w i := by unfold w; positivity
  have T : damageEnvelope (seen G (b i)) V P ≤ 4*(b i:ℝ)^2*w i*z i := by
    refine bound.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left choose (by norm_num)) hW) hY
      (sum_nonneg fun _ _ => by unfold Hazard.prob; positivity) (by positivity)
  exact (not_lt_of_ge (T.trans total.le)) bad

theorem damageEnvelope_window {u b : ℕ → ℕ} {a v : ℝ} (h : Peak u b a)
    (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hv : max (a-1) (1/5) < v) :
    rare (u:=u) fun i => univ.filter (fun G : Graph (u i) =>
      ∃ (V : Block (u i)) (P : Finset (Block (u i))) (k : ℕ),
        P ∈ parts V (b i) k ∧ 949*u i ≤ 1000*V.card ∧
        (u i:ℝ)^v < damageEnvelope (seen G (b i)) V P) := by
  have cost : -(29/10:ℝ) * log (47/50:ℝ) ≤ 1/5 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 1 / (47/50) by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_one, zero_sub] at h
    norm_num at h
    linarith
  have short := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<1000)).mul h.small).smaller
    (OrderAt.base h.large) h.large (by norm_num)
  refine rare.sub (damageEnvelope_window_fraction h ha ha' (by norm_num : (1/2:ℝ) ≤ 47/50)
    (by norm_num) le_rfl cost hv) ?_
  filter_upwards [short] with i small G hG
  obtain ⟨V,P,k,hp,large,bad⟩ := (mem_filter.mp hG).2
  have r : (1000:ℝ)*b i ≤ u i := small.le
  have rnat : 1000*b i ≤ u i := by exact_mod_cast r
  have hcard : b i ≤ V.card := by omega
  have room : (47/50:ℝ)*u i ≤ ((V.card-b i:ℕ):ℝ) := by
    have l : (949:ℝ)*u i ≤ 1000*V.card := by exact_mod_cast large
    rw [Nat.cast_sub hcard]
    linarith
  exact mem_filter.mpr ⟨mem_univ _,V,P,k,hp,room,bad⟩

end Response.Zigzag.Replica.FibreRepair
