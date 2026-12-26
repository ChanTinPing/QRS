module

public import SATDotRayTransport
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.RayMoment
open Atom Arms Finset Pack
set_option exponentiation.threshold 2000
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

def radix : ℕ := 2^896

def next (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, z =>
    let r := z >>> 896
    ((z % radix - r % radix)*a / (10^22)) + ((next a k r) <<< 896)

def step (a z : ℕ) : ℕ → ℕ
  | 0 => z
  | k+1 => next a (248-k) (step a z k)

def coeffL (x : Fin 62) := scale-(raw x).1
def initTable (V : Fin 62 → ℕ) (x : Fin 62) (i j : ℕ) :=
  digit radix (step (coeffL x) (V x) i) j

theorem radix_pos : 0 < radix := by decide +kernel

theorem digit_hi (z j : ℕ) : digit radix z (j+1) = digit radix (z >>> 896) j := by
  rw [digit,digit,pow_succ',Nat.shiftRight_eq_div_pow,←Nat.div_div_eq_div_mul]
  rfl

theorem digit_lo (z : ℕ) : digit radix z 0 = z % radix := by
  rw [digit,pow_zero,Nat.div_one]

theorem term_le (x : Fin 62) (a b : ℕ) : term x a b ≤ a := by
  have h : (a-b)*(scale-(raw x).1) ≤ a*scale :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  exact (Nat.div_le_div_right h).trans (Nat.mul_div_cancel _ scale_pos).le

theorem next_eq (x : Fin 62) (k z : ℕ) :
    next (coeffL x) (k+1) z =
      term x (z%radix) ((z>>>896)%radix) + next (coeffL x) k (z>>>896)*radix := by
  change _ = _ + _ * 2^896
  rw [←Nat.shiftLeft_eq]
  rfl

theorem next_digit (x : Fin 62) (j z k : ℕ) (h : j < k) :
    digit radix (next (coeffL x) k z) j =
      term x (digit radix z j) (digit radix z (j+1)) := by
  induction j generalizing z k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [digit_lo,next_eq,digit_hi,digit_lo,digit_lo,Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt ((term_le x (z%radix) ((z>>>896)%radix)).trans_lt
        (Nat.mod_lt _ radix_pos))
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have eq : (next (coeffL x) (k+1) z) >>> 896 =
          next (coeffL x) k (z>>>896) := by
        rw [next_eq,Nat.shiftRight_eq_div_pow]
        change (term x (z%radix) ((z>>>896)%radix) + _*radix)/radix = _
        rw [Nat.add_mul_div_right _ _ radix_pos,Nat.div_eq_of_lt
          ((term_le _ _ _).trans_lt (Nat.mod_lt _ radix_pos)),zero_add]
      rw [digit_hi,eq,ih _ _ (by omega),digit_hi z (j+1),digit_hi z j]

theorem init_step (V : Fin 62 → ℕ) : Trajectory (initTable V) := by
  intro x i j _ hj
  unfold initTable
  rw [step]
  exact next_digit x _ _ _ (by omega)

noncomputable section
theorem init_bound (V : Fin 62 → ℕ) (h : Start (initTable V))
    (x : Fin 62) (i j : ℕ) (hi : i ≤ 124) (hj : i+j ≤ 248) :
    initTable V x i j ≤ 2^850 := by
  induction i with
  | zero =>
    have hu := (h x j (by omega)).1
    have he : row x 0 j ≤ 1 := by
      have hh : (∑ x,row x 0 j) ≤ (∑ i,w i) := by
        rw [←minus_zero,minus]
        apply sum_le_sum
        intro a _
        simp only [pow_zero,mul_one]
        exact mul_le_of_le_one_right (w_nonneg _) (pow_le_one₀ (v_mem a).1 (v_mem a).2.le)
      rw [w_mass] at hh
      exact (single_le_sum (f:=fun x => row x 0 j) (fun x _ => row_nonneg _ _ _)
        (mem_univ x)).trans hh
    have hm := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg scale832 (α:=ℝ))
    have hn : (initTable V x 0 j:ℝ) ≤ (2:ℝ)^850 := by
      norm_num [scale832] at hm hu
      linarith only [hu,hm]
    exact_mod_cast hn
  | succ i ih =>
    rw [init_step V x i j hi hj]
    exact (term_le _ _ _).trans (ih (by omega) (by omega))

end
def sumRow (V : Fin 62 → ℕ) (i : ℕ) := ∑ x,step (coeffL x) (V x) i

theorem sum_digits {z : Fin 62 → ℕ} (j : ℕ)
    (h : ∀ x d, d ≤ j → digit radix (z x) d ≤ 2^850) :
    digit radix (∑ x,z x) j = ∑ x,digit radix (z x) j := by
  have hh : ∑ x, z x%radix < radix := by
    have hs := sum_le_sum (s:=univ) fun x _ => h x 0 (Nat.zero_le j)
    simp only [digit_lo,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
    exact hs.trans_lt (by decide +kernel)
  induction j generalizing z with
  | zero =>
    simp only [digit_lo]
    have he : (∑ x,z x) = (∑ x,z x%radix) + radix*(∑ x,z x/radix) := by
      rw [mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun x _ => (Nat.mod_add_div _ _).symm
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
  | succ j ih =>
    have he : (∑ x,z x) = (∑ x,z x%radix) + radix*(∑ x,z x/radix) := by
      rw [mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun x _ => (Nat.mod_add_div _ _).symm
    have hd : (∑ x,z x) >>> 896 = ∑ x, z x>>>896 := by
      simp only [Nat.shiftRight_eq_div_pow,←show radix=2^896 from rfl]
      rw [he,Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt hh,zero_add]
    have ht : ∀ x d, d ≤ j → digit radix (z x>>>896) d ≤ 2^850 := by
      intro x d hd'
      rw [←digit_hi]
      exact h x _ (by omega)
    have hu : (∑ x,(z x>>>896)%radix) < radix := by
      have hs := sum_le_sum (s:=univ) fun x _ => ht x 0 (Nat.zero_le j)
      simp only [digit_lo,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
      exact hs.trans_lt (by decide +kernel)
    simp only [digit_hi]
    rw [hd,ih ht hu]

theorem sumRow_digit (V : Fin 62 → ℕ) (h : Start (initTable V)) (i j : ℕ)
    (hi : i ≤ 124) (hj : i+j ≤ 248) :
    digit radix (sumRow V i) j = ∑ x,initTable V x i j :=
  sum_digits j (fun x d hd => init_bound V h x i d hi (by omega))

#print axioms init_step
#print axioms sumRow_digit
def readAt (s z k : ℕ) := (z >>> (640*(s-k))) % lane

def directValid (P : ℕ → ℕ → ℕ → ℕ) (N : ℕ → ℕ → ℤ) (s t z : ℕ) : Bool :=
  decide (z < 1 <<< (640*(s+1))) &&
    (List.range (s+1)).all (fun k =>
      decide (readAt s z k ≤ 2^372) &&
      (decide (t<k) || DigitTest (P (s-k) (t-k) (k+2)) (N (s+t-k+2) (k+2))
        (readAt s z k)))

theorem read_eq (s z k : ℕ) : readAt s z k = digit lane z (s-k) := by
  rw [readAt,digit,lane,Nat.shiftRight_eq_div_pow,pow_mul]

theorem valid_spec {P : ℕ → ℕ → ℕ → ℕ} {N : ℕ → ℕ → ℤ} (h : Enclosure P N)
    {S T z : ℕ} (hs : S ≤ 120) (ht : T ≤ 120) (hz : directValid P N S T z = true) :
    ∃ F : Fin (S+1) → ℕ, z = reverse lane F ∧ (∀ k, F k ≤ 2^372) ∧
      ∀ k : Fin (S+1), k.val ≤ T →
        moments w u v (S-k.val) (T-k.val) (k.val+2) * (grid:ℝ) + bias ≤ (F k:ℝ) := by
  obtain ⟨hsize,hv⟩ := Bool.and_eq_true_iff.mp hz
  refine ⟨fun k => readAt S z k.val,?_,?_,?_⟩
  · have he : z < lane^(S+1) := by
      rw [lane,←pow_mul,←one_mul (2^(640*(S+1))),←Nat.shiftLeft_eq]
      exact of_decide_eq_true hsize
    simp only [read_eq]
    rw [pack_reverse_digits_mod (by decide +kernel),Nat.mod_eq_of_lt he]
  · intro k
    have hh := List.all_eq_true.mp hv k.val (List.mem_range.mpr k.isLt)
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1
  · intro k hk
    have hh := List.all_eq_true.mp hv k.val (List.mem_range.mpr k.isLt)
    have hx := (Bool.and_eq_true_iff.mp hh).2
    have hn : ¬T < k.val := by omega
    simp only [hn,decide_false,Bool.false_or] at hx
    apply h.upper _ _ _ _ (by omega) (by omega)
    rw [show S-k.val+(T-k.val)+(k.val+2)=S+T-k.val+2 by omega]
    exact hx

#print axioms valid_spec
end Response.SATSign.Middle.NorthFinite.RayMoment
