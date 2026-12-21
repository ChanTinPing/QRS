module

public import SATDotRayCarry
public import SATDotRayTickets
@[expose] public section

/-! Concrete closure of the packet recurrence. Signed moments use a
single magnitude packet per k and a global factor (-1)^k; no signed
word borrows. Small negative states are not clipped by the checker. -/
namespace Response.SATSign.Middle.NorthFinite.RayMoment
open Pack Arms
set_option exponentiation.threshold 2000
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

def ntest (a b n : ℕ) : Bool :=
  let L := 1 <<< (896*n)
  clean a (n+1) && clean b n && decide ((b+(a>>>896))%L=a%L)

theorem ntest_ok {a b n : ℕ} (h : ntest a b n) (j : ℕ) (hj : j < n) :
    digit radix b j + digit radix a (j+1) = digit radix a j := by
  simp only [ntest,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨ha,hb⟩,he⟩
  have hh := congr_low he j hj
  have hl : ∀ d, d ≤ j → digit radix b d + digit radix (a>>>896) d < radix :=
    fun d hd => by
      rw [←digit_hi]
      exact lt_of_le_of_lt (Nat.add_le_add (clean_le hb d (by omega))
        (clean_le ha (d+1) (by omega))) (by decide +kernel)
  rw [digit_sum hl,←digit_hi] at hh
  exact hh

def rd (a j : ℕ) := (a >>> (896*j)) % radix
theorem rd_eq (a j : ℕ) : rd a j = digit radix a j := by
  rw [rd,digit,radix,Nat.shiftRight_eq_div_pow,pow_mul]

def pm (V : ℕ → ℕ → ℕ) (i j k : ℕ) := rd (V k i) j
def nm (W : ℕ → ℕ) (n k : ℕ) : ℤ := (-1:ℤ)^k * (rd (W k) n:ℤ)

def ptestRow (V : ℕ → ℕ → ℕ) (k : ℕ) :=
  (List.range (124-k)).all fun i => ptest (V k i) (V k (i+1)) (V (k+1) i) (124-k)

def ntestAll (W : ℕ → ℕ) :=
  (List.range 248).all fun k => ntest (W k) (W (k+1)) (248-k)

def agrees (u v n : ℕ) := decide (u % (1 <<< (896*n)) = v % (1 <<< (896*n)))

theorem packets (V : ℕ → ℕ → ℕ) (W : ℕ → ℕ) (B : ℕ → ℕ)
    (hB : ∀ i, i ≤ 124 → B i = sumRow minusRow i)
    (hp₀ : (List.range 125).all fun i => agrees (V 0 i) (B i) 125)
    (hn₀ : agrees (W 0) (B 0) 249)
    (hp : ∀ k, k < 124 → ptestRow V k)
    (hn : ntestAll W) : Enclosure (pm V) (nm W) := by
  apply build_enclosure (initTable minusRow) start_actual (init_step _)
  · intro i j hi hj
    have hx := List.all_eq_true.mp hp₀ i (List.mem_range.mpr (by omega))
    rw [pm,rd_eq,congr_low (of_decide_eq_true hx) j (by omega),hB i hi]
    exact sumRow_digit _ start_actual i j hi (by omega)
  · intro n hn'
    rw [nm,pow_zero,one_mul,rd_eq,congr_low (of_decide_eq_true hn₀) n (by omega),hB 0 (by omega)]
    exact congrArg Nat.cast (sumRow_digit _ start_actual 0 n (by omega) (by omega))
  · intro i j k hi hj
    have he := List.all_eq_true.mp (hp k (by omega)) i (List.mem_range.mpr (by omega))
    simp only [pm,rd_eq]
    exact ptest_ok he j (by omega)
  · intro n k hk
    have ht := List.all_eq_true.mp hn k (List.mem_range.mpr (by omega))
    have hu := ntest_ok ht n (by omega)
    simp only [nm,rd_eq,pow_succ,←hu,Nat.cast_add]
    ring

#print axioms packets
end Response.SATSign.Middle.NorthFinite.RayMoment
