module

public import SATDotRayBill
@[expose] public section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.PackBill
open Pack Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096

def plus (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => plus f k + f k

theorem plus_eq (f : ℕ → ℕ) (n : ℕ) : plus f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [plus]
  | succ k ih => rw [plus,ih,sum_range_succ]

/-- First physical order covered by each price class. -/
def first (j : ℕ) : ℕ := (#[2,4,8,15,26,40,62,98][j]?).getD 98

theorem first_hi (j : ℕ) (hj : j < 8) : first j - 1 ≤ 97 := by
  have h : (List.range 8).all fun i => decide (first i - 1 ≤ 97) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

def each (i : Arms.Idx) (g : ℕ) (a : ℕ → ℕ) :=
  plus (fun j => a (chainA i (first j-1)) <<< (192*j)) 8 *
  emit (tariff (costAt g)) (write (inc i) 26) 26 (192*8) 27 (chainB i 0)

theorem each_spec (i : Arms.Idx) (g : ℕ) (a : ℕ → ℕ) :
    each i g a = flat (radix^8) 27 (fun t => flat radix 8
      (fun j => a (chainA i (first j-1)) * tariff (costAt g) (chainB i t))) := by
  unfold each chainB
  simp only [plus_eq, emit_read, Nat.add_zero,pow_mul,flat,mul_sum,sum_mul,Nat.shiftLeft_eq]
  refine sum_congr rfl ?_
  intro t _
  refine sum_congr rfl ?_
  intro j _
  unfold radix
  ring

def hpack (i : Arms.Idx) :=
   armWord i * (plus (fun g => each i g (fun z => blockWord z g)) 7 + each i 7 ta)
def hstrip (i : Fin 62) := add62 (fun j => hpack (i,j))
def hcells (j t : ℕ) := ∑ i, armWord i * highWord (chainA i (first j-1)) (chainB i t)

theorem hpack_spec (i : Arms.Idx) :
    hpack i = flat (radix^8) 27 (fun t => flat radix 8
      (fun j => armWord i * highWord (chainA i (first j-1)) (chainB i t))) := by
  unfold hpack
  simp only [plus_eq,each_spec,flat]
  rw [sum_comm,←sum_add_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro t _
  simp only [←sum_mul]
  rw [←add_mul,←mul_assoc,sum_comm,←sum_add_distrib,mul_sum]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  rw [←sum_mul,←add_mul]
  unfold highWord ta last
  ring

theorem hp_all : (∑ i, hpack i) =
    flat (radix^8) 27 (fun t => flat radix 8 (fun j => hcells j t)) := by
  simp only [hpack_spec,flat,hcells,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro t _
  rw [sum_comm]

theorem hcap {j t : ℕ} (hj : j < 8) (ht : t < 27) : hcells j t < radix := by
  have h (i : Arms.Idx) : (↑(armWord i * highWord (chainA i (first j-1)) (chainB i t)):ℝ) ≤
      Arms.w i * (4*(K58:ℝ)^3) := by
    have h₁ := (arm_close i).lo
    unfold des at h₁
    have h₂ := high_upper (leftBudget i (first_hi j hj)) (rightBudget i (show t ≤ 26 by omega))
    rw [div_le_iff₀ K_pos] at h₁
    rw [div_le_iff₀ (pow_pos K_pos 2)] at h₂
    rw [Nat.cast_mul]
    exact (mul_le_mul h₁ h₂ (by positivity) (mul_nonneg (Arms.w_nonneg i) K_pos.le)).trans_eq (by ring)
  have hh := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [←Nat.cast_sum,←sum_mul,Arms.w_mass,one_mul] at hh
  have hp : hcells j t ≤ 4*K58^3 := by unfold hcells; exact_mod_cast hh
  exact hp.trans_lt (by decide +kernel)

theorem hread {j t : ℕ} (hj : j < 8) (ht : t < 27) :
    digit radix (digit (radix^8) (∑ i, hpack i) t) j = hcells j t := by
  have h : ∀ b<27, flat radix 8 (fun a => hcells a b) < radix^8 :=
    fun _ hb => flat_bound (by decide) (fun _ ha => hcap ha hb)
  rw [hp_all,flat_digit (by positivity) h ht]
  exact flat_digit (by decide) (fun _ hi => hcap hi ht) hj

theorem hstrip_eq : (∑ i, hpack i) = add62 (fun i => hstrip i 62) 62 := by
  rw [Fintype.sum_prod_type,add62_eq]
  apply sum_congr rfl
  intro i _
  exact (add62_eq (fun j => hpack (i,j))).symm

#print axioms hread
#print axioms hstrip_eq
end Response.SATSign.Middle.NorthFinite.Atom.Markov.PackBill

