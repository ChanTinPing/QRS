module

public import RegularPlantedSingle
public import Response.Regular.ResidualProfileLight
@[expose] public section

/-! A shrinking histogram window for viable words inherits the residual
load bound of the planted star law. -/
open Filter Finset Real Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Residual SelfClass

variable {k d N : ℕ} {p : ℝ}

private theorem compare_good_tape (x : Fin N → GoodWord (Fin k) (d+1)) (hN : 0 < N)
    (rel : ∀ w, exp (-1) * starLaw p w.val ≤ Pivot.freq N (histogram x) w ∧
      Pivot.freq N (histogram x) w ≤ exp 1 * starLaw p w.val)
    (f : StarWord (Fin k) (d+1) → ℝ) (nn : ∀ w, 0 ≤ f w) :
    (N:ℝ) * (exp (-1) * (∑ w, starLaw p w * f w)) ≤ (∑ v, f (x v).val) ∧
      (∑ v, f (x v).val) ≤ (N:ℝ) * (exp 1 * (∑ w, starLaw p w * f w)) := by
  have emp : (∑ v, f (x v).val) =
      ∑ w : GoodWord (Fin k) (d+1), (histogram x w:ℝ) * f w.val := by
    simp only [hist_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul,
      ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp
  have count (w : GoodWord (Fin k) (d+1)) :
      (N:ℝ) * Pivot.freq N (histogram x) w = (histogram x w:ℝ) := by
    rw [Pivot.freq, mul_div_cancel₀ _ (by positivity)]
  rw [emp, ← good_sum p f]
  simp only [mul_sum]
  constructor
  · refine sum_le_sum fun w _ => ?_
    rw [← count w]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rel w).1 (Nat.cast_nonneg N)) (nn w.val)
  · refine sum_le_sum fun w _ => ?_
    rw [← count w]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rel w).2 (Nat.cast_nonneg N)) (nn w.val)

private theorem good_tape_wild_floor (g : FixedInput (Fin k) d p)
    (x : Fin N → GoodWord (Fin k) (d+1)) (hN : 0 < N)
    (rel : ∀ w, exp (-1) * starLaw p w.val ≤ Pivot.freq N (histogram x) w ∧
      Pivot.freq N (histogram x) w ≤ exp 1 * starLaw p w.val) :
    (N:ℝ) * B k d p 1 ≤ ((wilds (fun v => (x v).val)).card:ℝ) := by
  let f (i : Fin (d+1)) (w : StarWord (Fin k) (d+1)) :=
    if portPair w i = (none,none) then (1:ℝ) else 0
  have avg (i : Fin (d+1)) : (∑ w, starLaw p w * f i w) = (1-k*p)*(1-k*p)/q p k := by
    have eq := selected_site (C:=Fin k) p i none none
    rw [head_formula g.equation g.norm,
      ite_eq_left (by trivial : Response.Regular.allowed (none : Option (Fin k)) none),
      plantedLetter, Fintype.card_fin] at eq
    simpa only [f, mul_ite, mul_one, mul_zero] using eq
  have bound (i : Fin (d+1)) := (compare_good_tape x hN rel (f i) (fun _ => by unfold f; positivity)).1
  simp_rw [avg] at bound
  have a := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, sum_comm] at a
  have card : (∑ v, ∑ i, f i (x v).val) = ((wilds (fun v => (x v).val)).card:ℝ) := by
    simp only [wilds, card_filter, Fintype.sum_prod_type, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, f, tapePort, outTape, portPair, Prod.mk.injEq]
    refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
    exact if_congr and_comm rfl rfl
  rw [card] at a
  refine le_trans (le_of_eq ?_) a
  unfold B
  push_cast
  ring

private theorem good_tape_light (g : FixedInput (Fin k) d p)
    (hp : 0 < 1-2*p) (scale : weightScale k d p ≤ 1)
    (x : Fin N → GoodWord (Fin k) (d+1)) (hN : 0 < N)
    (rel : ∀ w, exp (-1) * starLaw p w.val ≤ Pivot.freq N (histogram x) w ∧
      Pivot.freq N (histogram x) w ≤ exp 1 * starLaw p w.val) :
    Light Prod.fst (join (fun v => (x v).val)) (wilds (fun v => (x v).val))
      (size (fun v => (x v).val)) := by
  refine Residual.light _ fun c => ?_
  have avg (i : Fin (d+1)) :
      ∑ y, starLaw p y * Residual.cost c i y ≤ 2*k*loadCost k d p / Z p k (d+1) := by
    have h := weighted_hit g hp i c
    rw [Fintype.card_fin] at h
    exact h
  have one (i : Fin (d+1)) : (∑ v, Residual.cost c i (x v).val) ≤
      (N:ℝ) * (exp 1 * (2*k*loadCost k d p / Z p k (d+1))) :=
    (compare_good_tape x hN rel _ (cost_nn c i)).2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (avg i) (exp_pos _).le) (Nat.cast_nonneg N))
  have a := sum_le_sum (s:=univ) (fun i _ => one i)
  rw [sum_comm, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at a
  calc
    _ ≤ (N:ℝ) * weightCost k d p 1 := by
      refine a.trans_eq ?_
      unfold weightCost
      push_cast
      ring
    _ ≤ (N:ℝ) * (B k d p 1 / 4) :=
      mul_le_mul_of_nonneg_left (weight_payment g (by norm_num) hp scale) (Nat.cast_nonneg N)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (good_tape_wild_floor g x hN rel) (by norm_num)

private theorem good_window_relative (g : FixedInput (Fin k) d p) {l : Filter ℕ}
    {η : ℕ → ℝ} (hη : Tendsto η l (𝓝 0)) :
    ∀ᶠ N in l, ∀ (t : GoodWord (Fin k) (d+1) → ℕ),
      (∀ w, |Pivot.freq N t w - starLaw p w.val| ≤ η N) →
      ∀ w, exp (-1) * starLaw p w.val ≤ Pivot.freq N t w ∧
        Pivot.freq N t w ≤ exp 1 * starLaw p w.val := by
  have margin (w : GoodWord (Fin k) (d+1)) :
      0 < min ((1 - exp (-1)) * starLaw p w.val) ((exp 1 - 1) * starLaw p w.val) := by
    have pos : 0 < starLaw p w.val := by
      rw [starLaw, ite_eq_left w.property]
      exact div_pos (prod_pos fun i _ => g.letter (w.val i)) g.star_pos
    have h₀ : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
    have h₁ : 1 < exp 1 := one_lt_exp_iff.mpr (by norm_num)
    exact lt_min (mul_pos (sub_pos.mpr h₀) pos) (mul_pos (sub_pos.mpr h₁) pos)
  have small : ∀ᶠ N in l, ∀ w : GoodWord (Fin k) (d+1),
      η N < min ((1 - exp (-1)) * starLaw p w.val) ((exp 1 - 1) * starLaw p w.val) :=
    eventually_all.mpr fun w => hη.eventually (gt_mem_nhds (margin w))
  filter_upwards [small] with N h t hfreq w
  obtain ⟨hl,hu⟩ := abs_le.mp (hfreq w)
  have h₀ := (h w).trans_le (min_le_left _ _)
  have h₁ := (h w).trans_le (min_le_right _ _)
  constructor <;> linarith

theorem good_window_valid_light (g : FixedInput (Fin k) d p)
    (hp : 0 < 1-2*p) (scale : weightScale k d p ≤ 1) {l : Filter ℕ} (hl : l ≤ atTop)
    {η : ℕ → ℝ} (hη : Tendsto η l (𝓝 0)) :
    ∀ᶠ N in l, ∀ x : Fin N → GoodWord (Fin k) (d+1),
      histogram x ∈ Mesh.Chart.window (Slot.singlePort (C:=Fin k))
        (fun w => starLaw p w.val) N (η N) →
      viable (fun v => (x v).val) ∧
        Light Prod.fst (join (fun v => (x v).val)) (wilds (fun v => (x v).val))
          (size (fun v => (x v).val)) := by
  filter_upwards [good_window_relative g hη, (eventually_gt_atTop 0).filter_mono hl] with N h hN x hx
  exact ⟨fun v => (x v).property, good_tape_light g hp scale x hN (h _ (Mesh.Chart.mem.mp hx).2)⟩

theorem singleTilt_valid_light (g : FixedInput (Fin k) d p)
    (hp : 0 < 1-2*p) (scale : weightScale k d p ≤ 1) {l : Filter ℕ} (hl : l ≤ atTop)
    {η : ℕ → ℝ} (hη : Tendsto η l (𝓝 0)) :
    ∀ᶠ N in l, ∀ x : StarTape (Fin N) (Fin k) (d+1),
      singleTilt k d p η N (histogram x) ≠ 0 →
      viable x ∧ Light Prod.fst (join x) (wilds x) (size x) := by
  filter_upwards [good_window_valid_light g hp scale hl hη] with N h x hx
  unfold singleTilt at hx
  obtain ⟨y, rfl⟩ := windowTilt_preimage _ _ _ _ hx
  rw [windowTilt_image] at hx
  apply h y
  by_contra outside
  exact hx (ite_eq_right outside)

end Response.Regular.PairingLimit.Planted
