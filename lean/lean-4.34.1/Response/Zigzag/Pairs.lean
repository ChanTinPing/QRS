module

public import Response.Zigzag.Tails
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots
open Residue
variable {n b j : ℕ} {S V : Block n} {Y : Finset (Label n b)} {r : ℝ} {i : Bool}

def cheap (i : Bool) := if i then (0.21:ℝ) else 0.055
def dear (i : Bool) := if i then (2.06:ℝ) else 0.055
def unit (i : Bool) (r : ℝ) := if i then exp (2+0.001) else exp r

def debit (V : Block n) (Y : Finset (Label n b)) (r : ℝ) (i : Bool) :=
  price V.card 0.001 r (Short.score Y) i

theorem debit_pair (V : Block n) (Y : Finset (Label n b)) (r : ℝ) (i : Bool) (S : Block n) :
    debit V Y r i S ≤ (unit i r / V.card)^S.card := by
  unfold debit price unit Short.score
  split_ifs <;> simp
  all_goals exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (exp_le_exp.mpr (by norm_num)) (by positivity)) _

theorem exchange (hn : 0 < n) (hx : 949*n ≤ 1000*V.card) {x y : ℝ} (h : x+0.054 ≤ y) :
    exp x / V.card ≤ exp y / n := by
  have hv : 0 < V.card := by omega
  have ht : (949:ℝ)*n ≤ 1000*V.card := by exact_mod_cast hx
  have hh : (n:ℝ) ≤ exp (y-x)*V.card := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Nat.cast_nonneg (α := ℝ) V.card)
    nlinarith
  rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos x),mul_comm] at hh
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hh

theorem debit_bound (hn : 0 < n) (hx : 949*n ≤ 1000*V.card) (hr : r ≤ 0.001)
    (Y : Finset (Label n b)) (i : Bool) (S : Block n) :
    debit V Y r i S ≤ exp (Cover.rate Y (cheap i) (dear i) S * S.card) / n^S.card := by
  rw [mul_comm _ (S.card:ℝ),exp_natCast_mul,← div_pow]
  unfold debit price Short.score Cover.rate cheap dear
  cases i <;> by_cases he : Short.near Y S <;> simp [he]
  all_goals exact pow_le_pow_left₀ (by positivity) (exchange hn hx (by linarith)) _
end Slots

namespace Slots
open Residue
variable {n b j : ℕ} {S V : Block n} {Y : Finset (Label n b)} {r : ℝ} {i : Bool} {H : ER.Edges n}

def twins (H : ER.Edges n) (V : Block n) :=
  (supports H V).filter fun S => S.card = 2

theorem short (hs : S ∈ supports H V) (hne : S ≠ ∅) : 2 ≤ S.card := by
  by_contra! hh
  have hc : inside S = ∅ := card_eq_zero.mp (by rw [inside_size,Nat.choose_eq_zero_of_lt hh])
  apply hne
  exact (mem_filter.mp hs).2.symm.trans (by simp [points,marked,hc])

theorem one_mark (hs : S ∈ twins H V) : (marked H S).card = 1 := by
  obtain ⟨hu,hc⟩ := mem_filter.mp hs
  have he := card_le_card (show marked H S ⊆ inside S from inter_subset_left)
  rw [inside_size,hc] at he
  have hh : (2:ℕ).choose 2 = 1 := by decide
  by_contra! h
  have hz : marked H S = ∅ := card_eq_zero.mp (by omega)
  have := (mem_filter.mp hu).2
  rw [hz] at this
  simp [points] at this
  rw [← this,card_empty] at hc
  omega

theorem twins_count (H : ER.Edges n) (V : Block n) : (twins H V).card ≤ (marked H V).card := by
  let f (e : Fin n × Fin n) := points {e}
  refine le_trans (card_le_card ?_) (card_image_le (f := f))
  intro S hs
  obtain ⟨e,he⟩ := card_eq_one.mp (one_mark hs)
  have hu := (mem_filter.mp hs).1
  have hx : e ∈ marked H S := he.symm ▸ mem_singleton_self e
  have hv := mem_powerset.mp (mem_filter.mp hu).1
  refine mem_image.mpr ⟨e,mem_inter.mpr ⟨Cover.mono_inside hv (mem_inter.mp hx).1,
    (mem_inter.mp hx).2⟩,?_⟩
  rw [show f e = points {e} from rfl,← he,(mem_filter.mp hu).2]
end Slots

namespace Slots
open Residue
variable {n b j : ℕ} {S V : Block n} {Y : Finset (Label n b)} {r : ℝ} {i : Bool}

def fee (Y : Finset (Label n b)) (V : Block n) (r : ℝ) (i : Bool) (j : ℕ) (S : Block n) :=
  activity (Zigzag.holes Y) 2 S * j.descFactorial S.card * debit V Y r i S

theorem fee_nn (Y : Finset (Label n b)) (V : Block n) (r : ℝ) (i : Bool) (j : ℕ) (S : Block n) :
    0 ≤ fee Y V r i j S := by
  refine mul_nonneg (mul_nonneg (activity_nn (by norm_num) _) (by positivity)) ?_
  unfold debit price
  split <;> positivity

def pairFee (Y : Finset (Label n b)) (V : Block n) (r : ℝ) (i : Bool) (j : ℕ) :=
  ((marked (Zigzag.holes Y) V).card:ℝ) * (j.descFactorial 2 * (unit i r / V.card)^2)

theorem fee_twins (Y : Finset (Label n b)) (V : Block n) (r : ℝ) (i : Bool) (j : ℕ) :
    ∑ S ∈ twins (Zigzag.holes Y) V, fee Y V r i j S ≤ pairFee Y V r i j := by
  unfold pairFee
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (twins_count _ _)) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro S hs
  have hc := (mem_filter.mp hs).2
  have he : S ≠ ∅ := by intro h; rw [h,card_empty] at hc; omega
  rw [fee,activity,ite_eq_right he,one_mark hs,pow_one,show (2:ℝ)-1 = 1 from by norm_num,
    one_mul,hc]
  exact mul_le_mul_of_nonneg_left (hc ▸ debit_pair V Y r i S) (by positivity)
end Slots

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots
open Residue
variable {n b j : ℕ} {S V : Block n} {Y : Finset (Label n b)} {r : ℝ} {i : Bool}

theorem fee_long (hn : 0 < n) (hx : 949*n ≤ 1000*V.card) (hr : r ≤ 0.001)
    (Y : Finset (Label n b)) (i : Bool) (hj : j < b) :
    ∑ S ∈ supports (Zigzag.holes Y) V with 3 ≤ S.card, fee Y V r i j S ≤
      Cover.tail Y (cheap i) (dear i) (b-1) := by
  let L := (supports (Zigzag.holes Y) V).filter fun S => 3 ≤ S.card
  have hh : L ⊆ (univ : Finset (Block n)).filter (fun S => 3 ≤ S.card) :=
    fun S hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hh
    (fun S _ _ => mul_nonneg (by positivity) (by unfold Cover.costOf;split; positivity;exact le_rfl)))
  apply sum_le_sum
  intro S hs
  have hm := (mem_filter.mp (mem_filter.mp hs).1).2
  have he : S ≠ ∅ := by
    have := (mem_filter.mp hs).2
    intro h; rw [h,card_empty] at this;omega
  rw [Cover.costOf,ite_eq_left hm,fee]
  refine le_trans (mul_le_mul_of_nonneg_left (debit_bound hn hx hr Y i S)
    (mul_nonneg (activity_nn (by norm_num) _) (by positivity))) ?_
  rw [activity,ite_eq_right he]
  have hw : (j.descFactorial S.card:ℝ) ≤ (b-1).descFactorial S.card :=
    Nat.cast_le.mpr (by rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose];exact Nat.mul_le_mul_left _ (Nat.choose_mono _ (by omega)))
  have hc := mul_le_mul (sub_le_self (2^(marked (Zigzag.holes Y) S).card:ℝ) zero_le_one)
    hw (by positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) ?_
  exact le_of_eq (by ring)
end Slots

namespace Slots
open Residue
variable {n b j : ℕ} {S V : Block n} {Y : Finset (Label n b)} {r : ℝ} {i : Bool}

theorem weight_bound (hn : 0 < n) (hx : 949*n ≤ 1000*V.card) (hr : r ≤ 0.001)
    (Y : Finset (Label n b)) (i : Bool) (hj : j < b) :
    weight (Zigzag.holes Y) V 0.001 r (Short.score Y) i j ≤
      1 + pairFee Y V r i j + Cover.tail Y (cheap i) (dear i) (b-1) := by
  let R := supports (Zigzag.holes Y) V
  let f := fee Y V r i j
  change ∑ S ∈ R, f S ≤ _
  rw [← sum_filter_add_sum_filter_not R (fun S => 3 ≤ S.card),add_comm]
  refine add_le_add ?_ (fee_long hn hx hr Y i hj)
  rw [← sum_filter_add_sum_filter_not _ (fun S => S = ∅)]
  refine add_le_add ?_ (le_trans ?_ (fee_twins Y V r i j))
  · have hh : ((R.filter fun S => ¬3 ≤ S.card).filter fun S => S = ∅) ⊆ {∅} :=
      fun S hs => mem_singleton.mpr (mem_filter.mp hs).2
    refine le_trans (sum_le_sum_of_subset_of_nonneg hh (fun S _ _ => fee_nn _ _ _ _ _ _)) ?_
    cases i <;> simp [f,fee,activity,debit,price,Short.score]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => fee_nn _ _ _ _ _ _)
  intro S hs
  obtain ⟨hu,he⟩ := mem_filter.mp hs
  obtain ⟨hs,hc⟩ := mem_filter.mp hu
  have := short hs he
  exact mem_filter.mpr ⟨hs,by omega⟩
end Slots
#print axioms Slots.weight_bound

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots
open Residue
variable {n b j : ℕ} {S V : Block n} {Y : Finset (Label n b)} {r w : ℝ} {i : Bool}

def rough (n b : ℕ) (w : ℝ) := w*(b:ℝ)^2 * ((b:ℝ)^2 * ((exp 3*2)/n)^2)

theorem rough_bound (hn : 0 < n) (hx : 949*n ≤ 1000*V.card) (hr : r ≤ 0.001)
    (hy : Y.card ≤ w) (i : Bool) (hj : j < b) : pairFee Y V r i j ≤ rough n b w := by
  have hh : (marked (Zigzag.holes Y) V).card ≤ Y.card * b^2 := by
    refine le_trans (card_le_card inter_subset_right) (le_trans card_biUnion_le ?_)
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro s _
    rw [inside_size,(mem_powersetCard.mp s.property).2]
    exact Nat.choose_le_pow _ _
  have hu : unit i r ≤ exp 3 := by
    cases i <;> simp only [unit,Bool.false_eq_true,ite_true,ite_false,exp_le_exp] <;> linarith
  have hs : unit i r / V.card ≤ exp 3*2 / n := by
    have hv : 0 < V.card := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    exact mul_le_mul hu (by exact_mod_cast (show n ≤ 2*V.card from by omega))
      (by positivity) (by positivity)
  have he : j.descFactorial 2 ≤ b^2 := (Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left hj.le _)
  have ht : 0 ≤ unit i r := by unfold unit; split <;> positivity
  unfold pairFee rough
  refine mul_le_mul (le_trans (Nat.cast_le.mpr hh) ?_) (mul_le_mul (by exact_mod_cast he)
    (pow_le_pow_left₀ (by positivity) hs 2) (by positivity) (by positivity)) (by positivity) ?_
  · push_cast
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  exact mul_nonneg (le_trans (Nat.cast_nonneg _) hy) (by positivity)
end Slots

namespace Slots
open Residue
variable {n b k : ℕ} {V : Block n} {G : Graph n} {r w t : ℝ}

theorem residual_control (hn : 0 < n) (hx : 949*n ≤ 1000*V.card) (hk : k ≤ n)
    (hr : 0 ≤ r) (hr' : r ≤ 0.001) (ht : 4 ≤ t) (hy : (seen G b).card ≤ w)
    (hl : rough n b w + (n:ℝ)^(-(0.82:ℝ)) ≤ t/(4*n))
    (hh : rough n b w + (n:ℝ)^(-(0.35:ℝ)) ≤ 0.0009*r)
    (ha : G ∉ Short.fail n b) (hb : G ∉ Cover.tails n b) :
    control (seen G b) V k (t/2) := by
  have hc : sparse (Zigzag.holes (seen G b)) V b k (Short.score (seen G b)) := by
    by_contra he
    exact ha (mem_filter.mpr ⟨mem_univ _,V,k,hx,he⟩)
  have he (S) : Short.score (seen G b) S ≤ S.card := by
    unfold Short.score
    split <;> omega
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hx' : (949:ℝ)*n ≤ 1000*V.card := by exact_mod_cast hx
  refine criterion (by omega) (by linarith : r ≤ 1/2) (by norm_num : (0:ℝ) ≤ 0.001) ht _ he hc
    (l := t/(4*n)) (h := 0.0009*r) ?_ ?_ ?_ ?_
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hk' (show 0 ≤ t by linarith)]
  · linarith [mul_le_mul_of_nonneg_right (show (0.0009:ℝ)*k ≤ 0.001*V.card by linarith) hr]
  · intro j hj
    have hu : Cover.tail (seen G b) (cheap false) (dear false) (b-1) ≤ (n:ℝ)^(-(0.82:ℝ)) := by
      by_contra! h
      exact hb (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine le_trans (weight_bound hn hx hr' (seen G b) false (mem_Ico.mp hj).2) ?_
    linarith [rough_bound hn hx hr' hy false (mem_Ico.mp hj).2,Real.add_one_le_exp (t/(4*n))]
  intro j hj
  have hu : Cover.tail (seen G b) (cheap true) (dear true) (b-1) ≤ (n:ℝ)^(-(0.35:ℝ)) := by
    by_contra! h
    exact hb (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine le_trans (weight_bound hn hx hr' (seen G b) true (mem_Ico.mp hj).2) ?_
  linarith [rough_bound hn hx hr' hy true (mem_Ico.mp hj).2,Real.add_one_le_exp (0.0009*r)]
end Slots
#print axioms Slots.residual_control

end Response.Zigzag.Replica
end
