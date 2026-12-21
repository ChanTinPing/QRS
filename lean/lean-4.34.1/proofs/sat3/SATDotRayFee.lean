module

public import SATDotRayDot
public import SATDotRayStream
@[expose] public section

/-! An a-priori bound for the discarded positive branch.  Each arm pair
is shared in the two products; we never multiply averaged factors. -/
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Pack Finset
set_option exponentiation.threshold 2000
set_option maxHeartbeats 600000

abbrev PC : ℕ := 10^18
def priced (p : ℕ → ℕ) (a m : ℕ) :=
  dot a (packetPrice (fun i => p i*K58/PC) m) m / K58

def tariff (p : ℕ → ℕ) (a : ℕ) :=
  p 26*K58/PC + priced (fun i => p i-p 26) a 26

def atomFee (p q : ℕ → ℕ) (a b : ℕ) :=
  tailWord a 98 * tariff q b + priced p a 98 * tailWord b 26

noncomputable section
def cost (r : ℕ) : ℝ := (r:ℝ)/PC
def charge (p : ℕ → ℕ) (x : ℕ → ℝ) (m : ℕ) :=
  weighted (fun i => cost (p i)) x m
def incl (p : ℕ → ℕ) (x : ℕ → ℝ) :=
  cost (p 26) + charge (fun i => p i - p 26) x 26

def ExactFee (p q : ℕ → ℕ) (x y : ℕ → ℝ) :=
  (1-mass x 98)*incl q y + charge p x 98*(1-mass y 26)

def Cheap (m : ℕ) (p : ℕ → ℕ) := ∀ i < m, p i ≤ 2*PC

variable {a b m : ℕ} {x y : ℕ → ℝ} {e d : ℝ} {p q : ℕ → ℕ}
theorem cost_le {r : ℕ} (h : r ≤ 2*PC) : cost r ≤ 2 := by
  rw [cost,div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem cheap_charge (hp : Cheap m p) (hx : Under x (dec a) m e)
    (hm : 0 < m) (hm' : m ≤ 98) :
    des (priced p a m) ≤ charge p (dec a) m ∧
    charge p x m - des (priced p a m) ≤ 2*e+2/K58 :=
  charged (p:=fun i => cost (p i)) hx hm hm' (fun i hi => cost_le (hp i hi))
    _ (fun i _ => ratio_floor (p i) (show 0<PC by decide +kernel))

theorem inexpensive {x : ℕ → ℝ} (hp : Cheap m p) (hn : ∀ i < m, 0 ≤ x i)
    (hm : mass x m ≤ 1) : charge p x m ≤ 2 := by
  have h : charge p x m ≤ weighted (fun _ => 2) x m :=
    weighted_le hn (fun i hi => cost_le (hp i hi))
  unfold weighted at h
  rw [←mul_sum] at h
  exact h.trans (mul_le_of_le_one_right (by norm_num) hm)

theorem charge_nn {x : ℕ → ℝ} (p : ℕ → ℕ) (hn : ∀ i < m, 0 ≤ x i) : 0 ≤ charge p x m :=
  weighted_nn (fun _ _ => by unfold cost; positivity) hn

theorem incl_bound (hq : Cheap 27 q) (hs : ∀ i < 26, q 26 ≤ q i)
    (hy : ∀ i < 26, 0 ≤ y i) (hm : mass y 26 ≤ 1) : incl q y ≤ 2 := by
  have hh : charge (fun i => q i-q 26) y 26 ≤ weighted (fun _ => 2-cost (q 26)) y 26 := by
    apply weighted_le hy
    intro i hi
    have h := cost_le (hq i (by omega))
    rw [cost,Nat.cast_sub (hs i hi),sub_div]
    unfold cost at h ⊢
    linarith only [h]
  unfold weighted at hh
  rw [←mul_sum] at hh
  have he := hh.trans (mul_le_of_le_one_right (sub_nonneg.mpr (cost_le (hq 26 (by decide)))) hm)
  unfold incl
  linarith only [he]

theorem tariff_spec (hq : Cheap 27 q) (hy : Under y (dec b) 26 d) :
    des (tariff q b) ≤ incl q (dec b) ∧ incl q y - des (tariff q b) ≤ 2*d + 3/K58 := by
  have hq' : Cheap 26 (fun i => q i-q 26) :=
    fun i hi => (Nat.sub_le _ _).trans (hq i (by omega))
  have h := cheap_charge hq' hy (by decide) (by decide)
  have h₀ := ratio_floor (q 26) (show 0<PC by decide +kernel)
  rw [tariff,des,Nat.cast_add,add_div]
  unfold incl cost
  refine ⟨add_le_add h₀.lo h.1,?_⟩
  have ht := h₀.hi
  have hu := h.2
  unfold des at ht hu
  linarith only [ht,hu]

theorem des_nn (j : ℕ) : 0 ≤ des j := by unfold des; positivity

theorem comparison (h : Under x (dec a) m e) (hm : 0 < m) (hm' : m ≤ 98)
    {f g err : ℝ} (hf : 0 ≤ f) (he : f-g ≤ err) (herr : 0 ≤ err) :
    (1-mass x m)*f - des (tailWord a m)*g ≤ err := by
  rw [tail_spec h hm hm']
  have ht : mass (dec a) m ≤ mass x m :=
    sum_le_sum (fun i hi => h.below i (mem_range.mp hi))
  have hzero : 0 ≤ mass (dec a) m := sum_nonneg (fun i _ => dec_nn a i)
  have hl := mul_le_mul_of_nonneg_right ht hf
  have hu := (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h.sub)).trans
    (mul_le_of_le_one_left herr (sub_le_self _ hzero))
  linarith only [hl,hu]

theorem fee_error (hp : Cheap 98 p) (hq : Cheap 27 q)
    (hx : Under x (dec a) 98 e) (hy : Under y (dec b) 26 d) (he : 0 ≤ e) (hd : 0 ≤ d) :
    ExactFee p q x y - (atomFee p q a b : ℝ)/K58^2 ≤ 2*e+2*d+5/K58 := by
  have hf : 0 ≤ incl q y := add_nonneg (by unfold cost; positivity)
    (charge_nn _ (fun i _ => hy.exactProb.nonneg i))
  have hg := charge_nn (m:=98) p (fun i _ => hx.exactProb.nonneg i)
  have h₁ := comparison hx (by decide) (by decide) hf (tariff_spec hq hy).2 (by positivity)
  have h₂ := comparison hy (by decide) (by decide) hg
    (cheap_charge hp hx (by decide) (by decide)).2 (by positivity)
  unfold des at h₁ h₂
  rw [ExactFee,atomFee,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,sq,add_div,
      ←div_mul_div_comm,←div_mul_div_comm]
  linarith only [h₁,h₂]

theorem fee_bound (hp : Cheap 98 p) (hq : Cheap 27 q) (hs : ∀ i < 26, q 26 ≤ q i)
    (hx : Under x (dec a) 98 e) (hy : Under y (dec b) 26 d) :
    (atomFee p q a b : ℝ)/K58^2 ≤ 4 := by
  have h₁ := (tariff_spec hq hy).1.trans (incl_bound hq hs hy.nn hy.sub)
  have h₂ := (cheap_charge hp hx (by decide) (by decide)).1.trans (inexpensive hp hx.nn hx.sub)
  have h₃ : des (tailWord a 98) ≤ 1 := by
    rw [tail_spec hx (by decide) (by decide)]
    exact sub_le_self _ (sum_nonneg (fun _ _ => dec_nn _ _))
  have h₄ : des (tailWord b 26) ≤ 1 := by
    rw [tail_spec hy (by decide) (by decide)]
    exact sub_le_self _ (sum_nonneg (fun _ _ => dec_nn _ _))
  have he := add_le_add (mul_le_mul h₃ h₁ (des_nn _) (by norm_num))
    (mul_le_mul h₂ h₄ (des_nn _) (by norm_num))
  unfold des at he
  rw [atomFee,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,sq,add_div,
      ←div_mul_div_comm,←div_mul_div_comm]
  exact he.trans (by norm_num)

#print axioms fee_error
#print axioms fee_bound
end
end Response.SATSign.Middle.NorthFinite.Atom.Markov

