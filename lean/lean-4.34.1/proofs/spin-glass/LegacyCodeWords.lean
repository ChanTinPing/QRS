module

public import PriorCodeWords
@[expose] public section

/-! # A code with the original exponential size and two simultaneous distances

The path transform keeps the first spin and records every successive
bond sign. It permutes the spin cube, so both families of tests have
the same exponential-moment estimate. The earlier random coding proof
required path separation to compare Gaussian maxima. We retain both
separations here while allowing the planted bits used in the direct
energy proof. The index set still has exactly floor(exp(L/100)) labels.
-/

namespace LegacyCode
open SpinChain Real PriorCode
noncomputable section

variable {L : ℕ}

def count (L : ℕ) := ⌊exp (L/100)⌋₊
abbrev Index (L : ℕ) := Fin (count L)

def path (x : Spin L) (i : Fin L) : Bool :=
  if h : 0 < i.val then
    decide (x ⟨i.val - 1, lt_trans (Nat.sub_lt h (Nat.succ_pos 0)) i.isLt⟩ = x i)
  else x i

private theorem next_bit (a b c : Bool) (he : decide (a = b) = decide (a = c)) :
    b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem injective : Function.Injective (path (L := L)) := by
  intro x y h
  have he (i : ℕ) (hi : i < L) : x ⟨i,hi⟩ = y ⟨i,hi⟩ := by
    induction i with
    | zero => simpa [path] using congrFun h ⟨0,hi⟩
    | succ i ih =>
      have hh := congrFun h ⟨i+1,hi⟩
      simp only [path, Nat.succ_pos, dite_true, Nat.add_sub_cancel, ih (by omega)] at hh
      exact next_bit _ _ _ hh
  exact funext fun i => he _ i.isLt

def perm (L : ℕ) : Equiv.Perm (Spin L) :=
  Equiv.ofBijective path (Finite.injective_iff_bijective.mp injective)

def Separate (x y : Spin L) : Prop :=
  |raw x y| < (L:ℝ)/4 ∧ |raw (path x) (path y)| < (L:ℝ)/4

theorem symm {x y : Spin L} (h : Separate x y) : Separate y x := by
  have hs (x y : Spin L) : raw x y = raw y x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold Separate
  rw [hs y x, hs (path y) (path x)]
  exact h

private theorem card_bound (hL : 128 ≤ L) (S : Finset (Index L)) :
    (S.card:ℝ)*4 < exp (L/32) := by
  have hS : (S.card:ℝ) ≤ exp (L/100) := by
    have hh : S.card ≤ count L := by simpa [Index] using S.card_le_univ
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
  have h2 : 4 ≤ exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [add_one_le_exp 1]
  refine (mul_le_mul hS h2 (by norm_num) (exp_pos _).le).trans_lt ?_
  rw [← exp_add,exp_lt_exp]
  have : (128:ℝ) ≤ L := by exact_mod_cast hL
  linarith

private theorem pays {x y : Spin L} (h : (L:ℝ)/4 ≤ |raw y x|) :
    exp (L/16) ≤ cost x y := by
  unfold cost
  rcases le_total 0 (raw y x) with h'|h'
  · rw [abs_of_nonneg h'] at h
    exact (exp_le_exp.mpr (by linarith : L/16 ≤ (1/4:ℝ)*raw y x)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  · rw [abs_of_nonpos h'] at h
    exact (exp_le_exp.mpr (by linarith : L/16 ≤ (-1/4:ℝ)*raw y x)).trans
      (le_add_of_nonneg_left (exp_pos _).le)

private def both (x y : Spin L) := cost x y + cost (path x) (path y)

private theorem both_sum (x : Spin L) :
    (∑ y : Spin L, both x y) ≤ 4 * (2:ℝ)^L * exp (L/32) := by
  have he : ∑ y : Spin L, cost (path x) (path y) = ∑ y : Spin L, cost (path x) y :=
    Equiv.sum_comp (perm L) (cost (path x))
  unfold both
  rw [Finset.sum_add_distrib,he]
  linarith [cost_sum x,cost_sum (path x)]

private theorem extend (hL : 128 ≤ L) (S : Finset (Index L)) (c : Index L → Spin L) :
    ∃ y : Spin L, ∀ j ∈ S, Separate y (c j) := by
  have h₁ := card_bound hL S
  by_contra! h
  have hb (y : Spin L) : exp (L/16) ≤ ∑ j ∈ S, both (c j) y := by
    obtain ⟨j,hj,hbad⟩ := h y
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => both (c j) y)
      (fun _ _ => by unfold both cost; positivity) hj)
    unfold both
    by_cases ht : |raw y (c j)| < (L:ℝ)/4
    · have hx : (L:ℝ)/4 ≤ |raw (path y) (path (c j))| :=
        le_of_not_gt fun hn => hbad ⟨ht,hn⟩
      exact (pays hx).trans (le_add_of_nonneg_left (by unfold cost; positivity))
    · exact (pays (le_of_not_gt ht)).trans (le_add_of_nonneg_right (by unfold cost; positivity))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hb y)
  rw [Finset.sum_comm] at hh
  have hu := hh.trans (Finset.sum_le_sum fun i _ => both_sum (c i))
  simp only [Finset.sum_const,Finset.card_univ, nsmul_eq_mul,
    show Fintype.card (Spin L) = 2^L by simp [Spin], Nat.cast_pow,Nat.cast_ofNat] at hu
  have hlt := mul_lt_mul_of_pos_right h₁
    (show 0 < (2:ℝ)^L * exp (L/32) by positivity)
  rw [show (L:ℝ)/16 = L/32 + L/32 by ring,exp_add] at hu
  linarith

theorem code (hL : 128 ≤ L) :
    ∃ c : Index L → Spin L, ∀ i j, i ≠ j → Separate (c i) (c j) := by
  classical
  have hh (S : Finset (Index L)) :
      ∃ c : Index L → Spin L, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Separate (c i) (c j) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ _ => false,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨y,hy⟩ := extend hL S c
      refine ⟨Function.update c a y,?_⟩
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl|hiS
      · rw [Function.update_self,Function.update_of_ne hij.symm]
        exact hy _ ((Finset.mem_insert.mp hj).resolve_left hij.symm)
      have hia : i ≠ a := by rintro rfl; contradiction
      rw [Function.update_of_ne hia]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [Function.update_self]
        exact symm (hy _ hiS)
      have hja : j ≠ a := by rintro rfl; contradiction
      rw [Function.update_of_ne hja]
      exact hc _ hiS _ hj hij
  obtain ⟨c,hc⟩ := hh Finset.univ
  exact ⟨c,fun i j => hc i (Finset.mem_univ _) j (Finset.mem_univ _)⟩



end
end LegacyCode
