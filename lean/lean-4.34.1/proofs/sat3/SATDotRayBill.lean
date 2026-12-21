module

public import SATDotRayHigh
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.PackBill
open Pack
set_option maxHeartbeats 0
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096

def emit (f : ℕ → ℕ) (g m step : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, z => f z + (emit f g m step n (roundPacket (z*g) m) <<< step)

def ta (a : ℕ) := tailWord a 98
def da (a : ℕ) := priced full a 98
def tb (b : ℕ) := tailWord b 26
def xb (b : ℕ) := tariff last b

def sa (i : Arms.Idx) (f : ℕ → ℕ) :=
  emit f (write (inc i) 98) 98 192 97 (chainA i 1)

def sb (i : Arms.Idx) (f : ℕ → ℕ) :=
  emit f (write (inc i) 26) 26 (192*97) 27 (chainB i 0)

def packet (i : Arms.Idx) :=
   armWord i * (sa i ta * sb i xb + sa i da * sb i tb)


open Finset
set_option maxHeartbeats 900000

def flat (B m : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range m, f i * B^i

theorem flat_bound {m B : ℕ} {f : ℕ → ℕ} (_hb : 0 < B) (hf : ∀ i<m, f i < B) :
    flat B m f < B^m := by
  induction m with
  | zero => simp [flat]
  | succ n ih =>
    rw [flat,sum_range_succ,add_comm,pow_succ' B n]
    have hh : f n+1 ≤ B := hf n (Nat.lt_succ_self _)
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (B^n) hh)
    rw [add_mul,one_mul]
    exact Nat.add_lt_add_left (ih fun j hj => hf j (by omega)) _

theorem flat_digit {m i B : ℕ} {f : ℕ → ℕ} (hb : 0 < B) (hf : ∀ j<m, f j < B)
    (hi : i < m) : digit B (flat B m f) i = f i := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [flat,sum_range_succ]
    by_cases ha : i=n
    · subst i
      rw [digit,Nat.add_mul_div_right _ _ (by positivity),
        ←flat, Nat.div_eq_of_lt (flat_bound (f:=f) (m:=n) hb fun j hj => hf j (by omega)),
        zero_add,Nat.mod_eq_of_lt (hf n hi)]
    · apply Eq.trans _ (ih (fun j hj => hf j (by omega)) (by omega))
      apply digit_reduce
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_right (pow_dvd_pow B (show i+1 ≤ n by omega)) _),add_zero,Nat.mod_mod]
      rfl

theorem emit_read (f : ℕ → ℕ) (g m d n z k : ℕ) :
    emit f g m d n (seek g z m k) =
    flat (2^d) n (fun i => f (seek g z m (i+k))) := by
  induction n generalizing k with
  | zero => simp [emit,flat]
  | succ n ih =>
    rw [emit,←seek,ih,flat,flat,sum_range_succ',Nat.shiftLeft_eq,sum_mul]
    rw [add_comm,Nat.zero_add,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.succ_add, Nat.add_succ,pow_succ,mul_assoc]

abbrev radix : ℕ := 2^192
def cells (s t : ℕ) := ∑ i, armWord i * atomFee full last (chainA i (s+1)) (chainB i t)

theorem packet_spec (i : Arms.Idx) :
    packet i = flat (radix^97) 27 (fun t => flat radix 97
      (fun s => armWord i * atomFee full last (chainA i (s+1)) (chainB i t))) := by
  unfold packet sa sb chainA chainB
  simp only [emit_read, Nat.add_zero,pow_mul,flat,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro t _
  refine sum_congr rfl ?_
  intro s _
  unfold atomFee ta tb da xb radix
  ring

theorem all_packets : (∑ i, packet i) =
    flat (radix^97) 27 (fun t => flat radix 97 (fun s => cells s t)) := by
  simp only [packet_spec,flat,cells,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro t _
  rw [sum_comm]

theorem cap {s t : ℕ} (hs : s < 97) (ht : t < 27) : cells s t < radix := by
  have h (i : Arms.Idx) : (↑(armWord i * atomFee full last (chainA i (s+1)) (chainB i t)):ℝ) ≤
      Arms.w i * (4*(K58:ℝ)^3) := by
    have h₁ := (arm_close i).lo
    unfold des at h₁
    have h₂ := fee_bound hfull hlast hsub
      (leftBudget i (show s+1 ≤ 97 by omega)) (rightBudget i (show t ≤ 26 by omega))
    rw [div_le_iff₀ K_pos] at h₁
    rw [div_le_iff₀ (pow_pos K_pos 2)] at h₂
    rw [Nat.cast_mul]
    exact (mul_le_mul h₁ h₂ (by positivity) (mul_nonneg (Arms.w_nonneg i) K_pos.le)).trans_eq (by ring)
  have hh := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [←Nat.cast_sum,←sum_mul,Arms.w_mass,one_mul] at hh
  have hp : cells s t ≤ 4*K58^3 := by unfold cells; exact_mod_cast hh
  exact hp.trans_lt (by decide +kernel)

theorem read_fee {s t : ℕ} (hs : s < 97) (ht : t < 27) :
    digit radix (digit (radix^97) (∑ i, packet i) t) s = cells s t := by
  have h : ∀ j<27, flat radix 97 (fun i => cells i j) < radix^97 :=
    fun _ hj => flat_bound (by decide) (fun _ hi => cap hi hj)
  rw [all_packets,flat_digit (by positivity) h ht]
  exact flat_digit (by decide) (fun _ hi => cap hi ht) hs

def idx (n : ℕ) : Fin 62 := ⟨n%62,Nat.mod_lt _ (by decide)⟩
def add62 (f : Fin 62 → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => f (idx j) + add62 f j

def strip (i : Fin 62) := add62 (fun j => packet (i,j))

theorem add62_eq (f : Fin 62 → ℕ) : add62 f 62 = ∑ j, f j := by
  have h (k : ℕ) : add62 f k = ∑ j ∈ range k, f (idx j) := by
    induction k with
    | zero => simp [add62]
    | succ n ih => rw [add62,ih,sum_range_succ,add_comm]
  rw [h,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have he : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [he]

theorem strip_eq : (∑ i, packet i) = add62 (fun i => strip i 62) 62 := by
  rw [Fintype.sum_prod_type,add62_eq]
  apply sum_congr rfl
  intro i _
  exact (add62_eq (fun j => packet (i,j))).symm

#print axioms strip_eq

#print axioms read_fee
end Response.SATSign.Middle.NorthFinite.Atom.Markov.PackBill

