module

public import SATDotNorthArms
public import SATDotNorthMinus
@[expose] public section

/-! 427 outward moment intervals from one fixed-point recurrence.
Packed sums have no carries because the total mass is one and each
rounding is downward. -/
namespace Response.SATSign.Middle.NorthFinite.Arms
open Finset

set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
def R : ℕ := 2^832
def B : ℕ := 2^896
def seed (i : Idx) := wt i * R / scale^2
def step (i : Idx) (x : ℕ) := x * vn i / den i
def packet (i : Idx) : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a => a + B * packet i n (step i a)
def read (z k : ℕ) := z / B^k % B
variable {J : Type} [Fintype J]
def packOver (j : J → Idx) (n : ℕ) (a : J → ℕ) := ∑ i, packet (j i) n (a i)
def packed (n : ℕ) (a : Idx → ℕ) := packOver id n a
def minusRow (x : Fin 62) := (List.ofFn fun i : Fin 62 => packet (x,i) 426 (seed (x,i))).sum

noncomputable section

lemma div_nat (x : ℕ) {d : ℕ} (h : 0 < d) :
    ((x/d : ℕ) : ℝ) ≤ (x:ℝ)/d ∧ (x:ℝ)/d ≤ ((x/d : ℕ) : ℝ)+1 := by
  have hd : (0:ℝ) < d := by exact_mod_cast h
  constructor
  · exact (le_div_iff₀ hd).mpr (by exact_mod_cast Nat.div_mul_le_self x d)
  · apply (div_le_iff₀ hd).mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (x/d))).le

def Encloses (a : J → ℕ) (x : J → ℝ) (err : ℝ) : Prop :=
  ∀ i, (a i:ℝ) ≤ x i ∧ x i ≤ (a i:ℝ)+err

theorem seed_bound : Encloses seed (fun i => w i * R) 1 := by
  intro i
  have h := div_nat (wt i * R) (pow_pos scale_pos 2)
  rw [Nat.cast_mul,Nat.cast_pow] at h
  dsimp only [w,seed]
  rw [div_mul_eq_mul_div]
  exact h

omit [Fintype J] in
theorem step_bound (j : J → Idx) {a : J → ℕ} {x : J → ℝ} {err : ℝ}
    (h : Encloses a x err) (he : 0 ≤ err) :
    Encloses (fun i => step (j i) (a i)) (fun i => x i * v (j i)) (err+1) := by
  intro i
  have hs : (step (j i) (a i):ℝ) ≤ (a i:ℝ) * v (j i) ∧ (a i:ℝ) * v (j i) ≤ (step (j i) (a i):ℝ)+1 := by
    unfold step v
    rw [← mul_div_assoc]
    simpa only [Nat.cast_mul] using div_nat (a i * vn (j i)) (den_pos (j i))
  refine ⟨hs.1.trans (mul_le_mul_of_nonneg_right (h i).1 (v_mem (j i)).1),?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (h i).2 (v_mem (j i)).1
  have h₂ := mul_le_mul_of_nonneg_left (v_mem (j i)).2.le he
  linarith only [hs.2,h₁,h₂]

lemma read_succ {z t : ℕ} (h : z < B) (n : ℕ) :
    read (z+B*t) (n+1) = read t n := by
  unfold read
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (show 0 < B by decide),
    Nat.div_eq_of_lt h,zero_add]

lemma read_zero {z : ℕ} (h : z < B) (t : ℕ) :
    read (z+B*t) 0 = z := by
  simp only [read,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

lemma packed_succ (j : J → Idx) (a : J → ℕ) (n : ℕ) :
    packOver j (n+1) a = (∑ i, a i) + B * packOver j n (fun i => step (j i) (a i)) := by
  simp only [packOver,packet,sum_add_distrib,mul_sum]

theorem packed_read (j : J → Idx) {a : J → ℕ} {x : J → ℝ} {err : ℝ}
    (hm : (∑ i, w (j i)) ≤ 1) (h : Encloses a x err) (he : 0 ≤ err) (hx : ∀ i, x i ≤ w (j i) * R)
    {n k : ℕ} (hk : k ≤ n) :
    (read (packOver j n a) k:ℝ) ≤ ∑ i, x i * v (j i)^k ∧
    (∑ i, x i * v (j i)^k) ≤ (read (packOver j n a) k:ℝ) + (Fintype.card J : ℝ)*(err + k) := by
  induction k generalizing n a x err with
  | zero =>
    have hz := sum_le_sum (s:=univ) fun i _ => (h i).1
    have hu := sum_le_sum (s:=univ) fun i _ => (h i).2
    have hc := sum_le_sum (s:=univ) fun i _ => hx i
    rw [← sum_mul] at hc
    replace hc := hc.trans (mul_le_of_le_one_left (Nat.cast_nonneg R) hm)
    have hsmall : ∑ i, a i < B := by
      have hz' := hz.trans hc
      rw [← Nat.cast_sum] at hz'
      exact lt_of_le_of_lt (by exact_mod_cast hz' : ∑ i, a i ≤ R) (by decide)
    have hr : read (packOver j n a) 0 = ∑ i, a i := by
      cases n with
      | zero => simp only [packOver,packet,read,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hsmall]
      | succ n => rw [packed_succ, read_zero hsmall]
    rw [hr,Nat.cast_sum]
    simp only [pow_zero,mul_one,Nat.cast_zero,add_zero]
    refine ⟨hz,?_⟩
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] using hu
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hz := sum_le_sum (s:=univ) fun i _ => (h i).1.trans (hx i)
      rw [← sum_mul,← Nat.cast_sum] at hz
      replace hz := hz.trans (mul_le_of_le_one_left (Nat.cast_nonneg R) hm)
      have hsmall : ∑ i, a i < B :=
        lt_of_le_of_lt (by exact_mod_cast hz : ∑ i, a i ≤ R) (by decide)
      have hn : ∀ i, x i * v (j i) ≤ w (j i) * R := by
        intro i
        exact (mul_le_of_le_one_right ((Nat.cast_nonneg _).trans (h i).1)
          (v_mem (j i)).2.le).trans (hx i)
      rw [packed_succ,read_succ hsmall]
      have hi := ih (step_bound j h he) (by positivity) hn (Nat.le_of_succ_le_succ hk)
      simpa only [pow_succ',mul_assoc,Nat.cast_succ,add_assoc,add_comm 1 (k:ℝ)] using hi

def V (k : ℕ) : ℝ := ∑ i, w i * v i ^ k

theorem bound {k : ℕ} (hk : k ≤ 426) :
    (read (packed 426 seed) k:ℝ) ≤ V k * R ∧
    V k * R ≤ (read (packed 426 seed) k:ℝ) + 3844*(1 + (k:ℝ)) := by
  have h := packed_read (id : Idx → Idx) w_mass.le seed_bound (by norm_num) (fun _ => le_rfl) hk
  unfold V
  rw [sum_mul]
  simpa only [packed,id_eq,mul_right_comm (w _) (R:ℝ),Idx,Fintype.card_prod,
    Fintype.card_fin,show 62*62 = 3844 by decide,Nat.cast_ofNat] using h

theorem minusRow_bound (x : Fin 62) {k : ℕ} (hk : k ≤ 426) :
    (read (minusRow x) k:ℝ) ≤ (∑ i : Fin 62, w (x,i) * v (x,i) ^ k) * R ∧
    (∑ i : Fin 62, w (x,i) * v (x,i) ^ k) * R ≤
      (read (minusRow x) k:ℝ) + 62*((k:ℝ)+1) := by
  have hmass : (∑ i : Fin 62, w (x,i)) ≤ 1 := by
    rw [← w_mass,Fintype.sum_prod_type]
    exact single_le_sum (f:= fun j : Fin 62 => ∑ i : Fin 62, w (j,i))
      (fun _ _ => sum_nonneg fun _ _ => w_nonneg _) (mem_univ x)
  have h := packed_read (fun i : Fin 62 => (x,i)) hmass
    (a:=fun i => seed (x,i)) (x:=fun i => w (x,i) * R) (err:=1)
    (fun i => seed_bound (x,i)) (by norm_num) (fun _ => le_rfl) hk
  rw [sum_mul]
  simpa only [minusRow,List.sum_ofFn,packOver,mul_right_comm (w _) (R:ℝ),
    Fintype.card_fin,Nat.cast_ofNat,add_comm 1 (k:ℝ)] using h

#print axioms minusRow_bound

#print axioms bound
end
end Response.SATSign.Middle.NorthFinite.Arms
