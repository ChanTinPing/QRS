module

public import ZigzagPlacementActivity
public import Mathlib.Algebra.Order.SuccPred
@[expose] public section

/-! The activity sum is dominated by the size-two and maximum-size terms.
Its consecutive ratios increase away from the top six sizes, where the
dyadic factor makes each of the remaining ratios at least one. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

def placementRatio (x j c i : ℕ) : ℝ :=
  ((j-i:ℕ):ℝ) * ((c-i:ℕ):ℝ) * 2^i / (((i+1:ℕ):ℝ) * ((x-j:ℕ):ℝ))

theorem placementTerm_succ {x j c i : ℕ} (hjx : j < x) (hi : 0 < i) :
    placementTerm x j c (i+1) = placementTerm x j c i * placementRatio x j c i := by
  have dpos : (0:ℝ) < ((x-j:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjx
  have ipos : (0:ℝ) < (i+1:ℕ) := by positivity
  have choose : ((j.choose (i+1):ℕ):ℝ) =
      (j.choose i:ℝ) * ((j-i:ℕ):ℝ) / ((i+1:ℕ):ℝ) := by
    apply (eq_div_iff ipos.ne').mpr
    exact_mod_cast Nat.choose_succ_right_eq j i
  have fall : (c-1).descFactorial (i+1-1) =
      (c-i) * (c-1).descFactorial (i-1) := by
    rw [Nat.add_sub_cancel]
    conv_lhs => rw [show i = (i-1)+1 by omega, Nat.descFactorial_succ]
    rw [show c-1-(i-1) = c-i by omega]
  have pairs : (i+1).choose 2 = i.choose 2 + i := by
    rw [Nat.choose_succ_succ']
    simp [add_comm]
  unfold placementTerm placementRatio
  rw [choose, fall, Nat.cast_mul, pairs, pow_add, pow_succ (1 / ((x-j:ℕ):ℝ))]
  field_simp [ipos.ne', dpos.ne']

private theorem ratio_mono_succ {x j c i : ℕ} (hx : j < x) (hi : 2 ≤ i)
    (hj : i+6 ≤ j) (hc : i+6 ≤ c) :
    placementRatio x j c i ≤ placementRatio x j c (i+1) := by
  let D : ℝ := ((x-j:ℕ):ℝ)
  let J : ℝ := ((j-(i+1):ℕ):ℝ)
  let C : ℝ := ((c-(i+1):ℕ):ℝ)
  have Dpos : 0 < D := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hx)
  have hj' : ((j-i:ℕ):ℝ) ≤ 6/5 * J := by
    have a : (5:ℝ) ≤ J := Nat.cast_le.mpr (show 5 ≤ j-(i+1) by omega)
    have e : j-i = (j-(i+1))+1 := by omega
    rw [e, Nat.cast_add, Nat.cast_one]
    change J+1 ≤ 6/5*J
    linarith
  have hc' : ((c-i:ℕ):ℝ) ≤ 6/5 * C := by
    have a : (5:ℝ) ≤ C := Nat.cast_le.mpr (show 5 ≤ c-(i+1) by omega)
    have e : c-i = (c-(i+1))+1 := by omega
    rw [e, Nat.cast_add, Nat.cast_one]
    change C+1 ≤ 6/5*C
    linarith
  have last : ((i+1+1:ℕ):ℝ) ≤ 4/3 * ((i+1:ℕ):ℝ) := by
    have a : (2:ℝ) ≤ i := by exact_mod_cast hi
    push_cast
    linarith
  have pos : (0:ℝ) < ((i+1:ℕ):ℝ) * D := by positivity
  have pos' : (0:ℝ) < ((i+1+1:ℕ):ℝ) * D := by positivity
  unfold placementRatio
  apply (div_le_div_iff₀ pos pos').mpr
  change ((j-i:ℕ):ℝ) * ((c-i:ℕ):ℝ) * 2^i * (((i+1+1:ℕ):ℝ) * D) ≤
    J * C * (2:ℝ)^(i+1) * (((i+1:ℕ):ℝ) * D)
  rw [pow_succ]
  calc
    _ = (((j-i:ℕ):ℝ) * ((c-i:ℕ):ℝ) * ((i+1+1:ℕ):ℝ)) * ((2:ℝ)^i * D) := by ring
    _ ≤ (((6/5)*J) * ((6/5)*C) * ((4/3)*((i+1:ℕ):ℝ))) * ((2:ℝ)^i * D) := by
      gcongr
    _ = (48/25:ℝ) * (J*C*((i+1:ℕ):ℝ)*((2:ℝ)^i * D)) := by ring
    _ ≤ 2 * (J*C*((i+1:ℕ):ℝ)*((2:ℝ)^i * D)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by unfold J C; positivity)
    _ = _ := by ring

private theorem ratio_late {x j c i : ℕ} (hx : j < x) (hcj : c ≤ j)
    (boost : ((x-j:ℕ):ℝ) * ((c+1:ℕ):ℝ) ≤ (2:ℝ)^(c-6))
    (hi : c-6 ≤ i) (hic : i < c) : 1 ≤ placementRatio x j c i := by
  let D : ℝ := ((x-j:ℕ):ℝ)
  have Dpos : 0 < D := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hx)
  unfold placementRatio
  apply (le_div_iff₀ (show (0:ℝ) < ((i+1:ℕ):ℝ) * D by positivity)).mpr
  rw [one_mul, mul_comm _ D]
  refine (mul_le_mul_of_nonneg_left ?_ Dpos.le).trans (boost.trans ?_)
  · exact_mod_cast (show i+1 ≤ c+1 by omega)
  · exact (pow_le_pow_right₀ (by norm_num) hi).trans
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast (show 1 ≤ j-i by omega)) (by exact_mod_cast (show 1 ≤ c-i by omega))))

theorem placementTerm_le_endpoints_between {x j c lo i hi : ℕ} (hx : j < x) (hcj : c ≤ j)
    (boost : ((x-j:ℕ):ℝ) * ((c+1:ℕ):ℝ) ≤ (2:ℝ)^(c-6))
    (hl : 2 ≤ lo) (hli : lo ≤ i) (hih : i ≤ hi) (hh : hi ≤ c) :
    placementTerm x j c i ≤ max (placementTerm x j c lo) (placementTerm x j c hi) := by
  let f := placementTerm x j c
  let r := placementRatio x j c
  have nonneg (i) : 0 ≤ f i := by unfold f placementTerm; positivity
  have step (i : ℕ) (h : 0 < i) : f (i+1) = f i * r i :=
    placementTerm_succ hx h
  by_cases early : ∀ t, lo ≤ t → t < i → r t ≤ 1
  · have falling : AntitoneOn f (Set.Icc lo i) := by
      apply antitoneOn_of_add_one_le Set.ordConnected_Icc
      intro t _ ht hs
      rw [step t (by have := ht.1; omega)]
      exact mul_le_of_le_one_right (nonneg t) (early t ht.1 (by have := hs.2; omega))
    exact (falling ⟨le_rfl,hli⟩ ⟨hli,le_rfl⟩ hli).trans (le_max_left _ _)
  · push Not at early
    obtain ⟨s,hs,hs',up⟩ := early
    have middle : MonotoneOn r (Set.Icc 2 (c-6)) := by
      apply monotoneOn_of_le_add_one Set.ordConnected_Icc
      intro t _ ht hn
      have h := hn.2
      exact ratio_mono_succ hx ht.1 (by omega) (by omega)
    have rising : MonotoneOn f (Set.Icc i hi) := by
      apply monotoneOn_of_le_add_one Set.ordConnected_Icc
      intro t _ ht hn
      have h := hn.2
      rw [step t (by have := ht.1; omega)]
      apply le_mul_of_one_le_right (nonneg t)
      by_cases endgame : c-6 ≤ t
      · exact ratio_late hx hcj boost endgame (by omega)
      · have bounds : s ≤ t ∧ t ≤ c-6 := by have := ht.1; omega
        exact up.le.trans (middle ⟨hl.trans hs, bounds.1.trans bounds.2⟩
          ⟨(hl.trans hli).trans ht.1, bounds.2⟩ bounds.1)
    exact (rising ⟨le_rfl,hih⟩ ⟨hih,le_rfl⟩ hih).trans (le_max_right _ _)

theorem placementTerm_le_endpoints {x j c i : ℕ} (hx : j < x) (hcj : c ≤ j)
    (boost : ((x-j:ℕ):ℝ) * ((c+1:ℕ):ℝ) ≤ (2:ℝ)^(c-6))
    (hi : 2 ≤ i) (hic : i ≤ c) :
    placementTerm x j c i ≤ max (placementTerm x j c 2) (placementTerm x j c c) :=
  placementTerm_le_endpoints_between hx hcj boost le_rfl hi hic le_rfl

end Response.Zigzag.Replica.FibreRepair
