module

public import SATDotRayTax
public import SATDotRaySegment
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open Pack PackBill Finset
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

def word (z j t : ℕ) := z >>> (192*(8*t+j)) % 2^192
theorem word_eq (j t : ℕ) (hj : j < 8) (ht : t < 27) :
    word (∑ i, hpack i) j t = hcells j t := by
  rw [←hread hj ht,word,Nat.shiftRight_eq_div_pow]
  let n := ∑ i, hpack i
  change n / 2^(192*(8*t+j)) % 2^192 = digit radix (n/(radix^8)^t % radix^8) j
  apply Eq.trans _ (digit_reduce (x:=n/(radix^8)^t) (B:=radix) (i:=j) (y:=n/(radix^8)^t % radix^8)
    (Nat.mod_mod_of_dvd _ (pow_dvd_pow radix hj)).symm)
  rw [digit,Nat.div_div_eq_div_mul,radix,pow_mul (2:ℕ) 192,←pow_mul (2^192:ℕ),pow_add]

def quarter (p c r n m : ℕ) : Bool :=
  decide (640018*132289363*(1000*PC*budget c + r*p*K58^3)*(m+n)^2*3*10^9 +
    121740767*n*(10^14*1000*p*K58^3*10^10) ≤
    878259233*m*(10^14*1000*p*K58^3*10^10))

def upper (j t : ℕ) := cap124 (first j + t)
def capped (t : ℕ) := min 3610000000 (cap124 (1+t))

def sample (z j t r : ℕ) :=
  let p := costAt j t
  let c := word z j t
  let n := upper j t
  decide (0 < p ∧ 0 < n) &&
    quarter p c r n n && quarter p c r n (capped t)
def tests (z : ℕ) := (List.range 26).all (fun t => sample z 7 t 114) &&
  (List.range 8).all (fun j => sample z j 26 97)

noncomputable section
def chargeAt (p c r : ℕ) : ℝ := scaleEta * (((budget c:ℝ) / (K58:ℝ)^3) / cost p + (r:ℝ)/1000)

theorem beyond {p c r n m : ℕ} (hp : 0 < p) (h : quarter p c r n m) :
    chargeAt p c r * ((m:ℝ)/10^10+(n:ℝ)/10^10)^2 ≤
      (rayR-1/3)*((m:ℝ)/10^10)+(rayR-2/3)*((n:ℝ)/10^10) := by
  have hh : (640018:ℝ)*132289363*(1000*PC*budget c + (r:ℝ)*p*K58^3)*((m:ℝ)+n)^2*3*10^9 +
    121740767*n*((10:ℝ)^14*1000*p*K58^3*10^10) ≤
    878259233*m*((10:ℝ)^14*1000*p*K58^3*10^10) := by exact_mod_cast of_decide_eq_true h
  have hk := K_pos
  unfold chargeAt scaleEta cost rayR
  norm_num [PC] at hh ⊢
  field_simp
  linarith only [hh]

theorem charge_nn' (p c r : ℕ) : 0 ≤ chargeAt p c r := by unfold chargeAt scaleEta cost;positivity

theorem point {j t r : ℕ} (hj : j < 8) (ht : t < 27)
    (h : sample (∑ i, hpack i) j t r)
    {s l : ℕ} (hs : first j ≤ s+2) (hl : t ≤ l) (hs' : group (s+2) = j) (hl' : min l 26 = t)
    {m n : ℝ} (hn : 0 ≤ n) (hnm : n ≤ m)
    (hnN : n ≤ (upper j t:ℝ) / 10^10) (hmB : m ≤ (capped t:ℝ) / 10^10) :
    scaleEta * (high (s,l) / price (s,l) + (r:ℝ)/1000) * (m+n)^2 ≤
      (rayR-1/3)*m + (rayR-2/3)*n := by
  simp only [sample,Bool.and_eq_true,decide_eq_true_eq,word_eq j t hj ht] at h
  obtain ⟨⟨⟨hp,hN⟩,h₁⟩,h₂⟩ := h
  have hb := beyond hp h₁
  have hu := beyond hp h₂
  have hC : 0 ≤ chargeAt (costAt j t) (hcells j t) r := charge_nn' _ _ _
  apply le_trans _ (segment hC hn hnm hnN hmB (by positivity) hb hu)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold chargeAt
  apply mul_le_mul_of_nonneg_left _ (by unfold scaleEta;positivity)
  apply add_le_add_left
  simp only [price,bill,hs',hl']
  apply div_le_div_of_nonneg_right _ (price_nn _ _)
  apply le_trans _ (high_average (first_hi _ hj) (by omega : t ≤ 26))
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (high_decr i (by omega : first j-1 ≤ s+1)
      hl) (Arms.w_nonneg i))

#print axioms point
end
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur

