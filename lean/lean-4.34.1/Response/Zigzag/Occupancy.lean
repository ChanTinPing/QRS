module

public import Response.Zigzag.Slots
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots

theorem paired (x z : ℕ) (hz : z ≤ x) :
    (x*(x-z))^z ≤ (x.descFactorial z)^2 := by
  induction z using Nat.strong_induction_on generalizing x with
  | ind z ih =>
    match z with
    | 0 => simp
    | 1 =>
      rw [pow_one,Nat.descFactorial_one,sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    | z+2 =>
      obtain ⟨y,rfl⟩ : ∃ y, x = y+1 := ⟨x-1,by omega⟩
      have hh := ih z (by omega) y (by omega)
      have hr : (y+1)*(y+1-(z+2)) ≤ y*(y-z) := by
        have ha : y+1-(z+2) + 1 = y-z := by omega
        nlinarith [show y+1-(z+2) ≤ y by omega]
      have he : (y+1)*(y+1-(z+2)) ≤ (y+1)*(y-z) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [pow_add,Nat.succ_descFactorial_succ,Nat.descFactorial_succ]
      exact (Nat.mul_le_mul ((Nat.pow_le_pow_left hr _).trans hh)
        (Nat.pow_le_pow_left he _)).trans_eq (by ring)
end Slots
namespace Slots
variable {x z : ℕ}

theorem first_factor (hz : z ≤ x) {r : ℝ} (h : x*exp (-(2*r)) ≤ ((x-z:ℕ):ℝ)) :
    ((x:ℝ)*exp (-r))^z ≤ (x.descFactorial z:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  have he : ((x:ℝ)*exp (-r))^2 ≤ x*((x-z:ℕ):ℝ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg x))
    rw [mul_pow,← exp_natCast_mul]
    push_cast
    rw [show (2:ℝ)* -r = -(2*r) by ring]
    ring
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) he z).trans ?_
  exact_mod_cast paired x z hz

theorem small_factor (hx : 0 < x) (hz : 2*z ≤ x) {r : ℝ} (h : (z:ℝ) ≤ x*r) :
    ((x:ℝ)*exp (-r))^z ≤ (x.descFactorial z:ℝ) := by
  apply first_factor (by omega)
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _))
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg z).trans h) (by positivity)
  rw [Nat.cast_sub (by omega)]
  nlinarith [mul_le_mul_of_nonneg_right
    (by exact_mod_cast hz : 2*(z:ℝ) ≤ x) hr]

theorem large_factor (hz : 1000*z ≤ 255*x) :
    ((x:ℝ)*exp (-0.15))^z ≤ (x.descFactorial z:ℝ) := by
  apply first_factor (by omega)
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have he : (1.01:ℝ)^30 ≤ exp (2*0.15) := by
    rw [show (2:ℝ)*0.15 = (30:ℕ)*(0.01:ℝ) by norm_num,exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 0.01]) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [Nat.cast_sub (by omega)]
  linarith [show 1000*(z:ℝ) ≤ 255*x by exact_mod_cast hz,Nat.cast_nonneg (α := ℝ) x]
end Slots

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots
variable {x z a : ℕ}

theorem floor (hz : z ≤ x) :
    ((x:ℝ)*exp (-1))^z ≤ (x.descFactorial z:ℝ) := by
  by_cases h : z = 0
  · simp [h]
  have hp : (0:ℝ) < z := by positivity
  have hx : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hc := Indexed.choose_low hz (y := log x - log z)
    (by rw [← log_div hx.ne' hp.ne',exp_log (by positivity)]; exact le_of_eq (by field_simp))
  have hf : exp (z*log z-z) ≤ (z.factorial:ℝ) := by
    have := Nat.factorial_pos z
    rw [← le_log_iff_exp_le (by positivity)]
    linarith [(factorial_error (show 1 ≤ z by omega)).1]
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul hf hc (exp_pos _).le (by positivity))
  rw [← exp_add,mul_pow,← exp_natCast_mul,
    show (z:ℝ)*log z-z+z*(log x-log z) = z*log x + z * -1 by ring,
    exp_add,exp_natCast_mul,exp_natCast_mul,exp_log hx]

theorem later (ha : 1000*a ≤ 255*x) (hz : z ≤ x-a) :
    ((x:ℝ)*exp (-2))^z ≤ ((x-a).descFactorial z:ℝ) := by
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ z) (floor hz)
  rw [show (-2:ℝ) = -1 + -1 by norm_num,exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _))
  rw [Nat.cast_sub (by omega)]
  linarith [show 1000*(a:ℝ) ≤ 255*x by exact_mod_cast ha,Nat.cast_nonneg (α := ℝ) x]

theorem split_factor (ha : 1000*a ≤ 255*x) (haz : a ≤ z) (hz : z ≤ x) :
    ((x:ℝ)*exp (-0.15))^a * ((x:ℝ)*exp (-2))^(z-a) ≤ (x.descFactorial z:ℝ) := by
  have hh := mul_le_mul (large_factor ha)
    (later ha (Nat.sub_le_sub_right hz a)) (by positivity) (by positivity)
  exact hh.trans_eq (by rw [mul_comm];exact_mod_cast Nat.descFactorial_mul_descFactorial (n := x) haz)

end Slots

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots
variable {x z a : ℕ} {u r : ℝ}

theorem scalar (hx : 0 < x) (hz : z ≤ x)
    (ha : 1000*a ≤ 255*x) (haz : a ≤ z)
    (hr : r ≤ 1/2) (hu : 0 ≤ u) :
    ((x-z).factorial:ℝ) ≤ x.factorial *
      ((exp r/x)^z + exp (-u*(x*r)) * ((exp (0.15+u)/x)^a * (exp (2+u)/x)^(z-a))) := by
  have hx' : (0:ℝ)<x := by positivity
  have hh : ((x-z).factorial:ℝ) * x.descFactorial z = x.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hz
  rw [← hh,mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  rw [mul_add]
  rcases le_total (z:ℝ) (x*r) with h|h
  · have hh' : 2*z ≤ x := by exact_mod_cast (show 2*(z:ℝ) ≤ x by nlinarith)
    refine le_trans (b := ((x:ℝ)*exp (-r))^z * (exp r/x)^z) ?_
      (le_trans (mul_le_mul_of_nonneg_right (small_factor hx hh' h) (by positivity))
        (le_add_of_nonneg_right (by positivity)))
    rw [← mul_pow,exp_neg]
    field_simp
    simp
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (split_factor ha haz hz) (by positivity))
  have he (f : ℝ) (j : ℕ) :
      ((x:ℝ)*exp (-f))^j * (exp (f+u)/x)^j = exp (j*u) := by
    rw [← mul_pow,exp_neg,exp_add,exp_natCast_mul]
    field_simp
  rw [show ∀ a b c d e : ℝ, a*b*(c*(d*e)) = c*((a*d)*(b*e)) by intros;ring,
    he,he,← exp_add,← exp_add,one_le_exp_iff,Nat.cast_sub haz]
  nlinarith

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
variable {n b k x : ℕ} {V : Block n} {P : Finset (Block n)} {u r : ℝ}

def charge (x : ℕ) (u r : ℝ) (i : Bool) :=
  if i then exp (-u*(x*r)) else 1

def price (x : ℕ) (u r : ℝ) (a : Block n → ℕ) (i : Bool) (S : Block n) :=
  if i then (exp (0.15+u)/x)^(a S) * (exp (2+u)/x)^(S.card - a S)
  else (exp r/x)^S.card

theorem admissible {S : P → Block n} (hp : P ∈ parts V b k)
    (σ : Equiv.Perm V) (hs : fits S Subtype.val σ) :
    (↑(univ : Finset P) : Set P).PairwiseDisjoint S := by
  intro i _ j _ hne
  exact disjoint_left.mpr fun x hi hj => disjoint_left.mp
    ((mem_filter.mp hp).2.2.2 i.val i.property j.val j.property
      (fun he => hne (Subtype.ext he))) (hs i x hi) (hs j x hj)

theorem denominator (hx : 0 < V.card) (hr : r ≤ 1/2) (hu : 0 ≤ u)
    (a : Block n → ℕ) (ha : ∀ S, a S ≤ S.card)
    (S : P → Block n) (hv : ∀ i, S i ⊆ V)
    (hd : (↑(univ : Finset P) : Set P).PairwiseDisjoint S)
    (hl : 1000*(∑ i, a (S i)) ≤ 255*V.card) :
    ((V.card - (univ.biUnion S).card).factorial : ℝ) ≤
      V.card.factorial * ∑ i, charge V.card u r i * ∏ j, price V.card u r a i (S j) := by
  have he : univ.biUnion S ⊆ V := by
    intro x h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact hv i hi
  have hz := card_le_card he
  rw [card_biUnion hd] at hz ⊢
  have hc : ∑ j, ((S j).card - a (S j)) = ∑ j, (S j).card - ∑ j, a (S j) := by
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (ha _)
  simp only [Fintype.sum_bool,charge,price,Bool.false_eq_true,↓reduceIte,one_mul,
    prod_mul_distrib,prod_pow_eq_pow_sum,hc]
  rw [add_comm]
  exact scalar hx hz hl (sum_le_sum fun _ _ => ha _) hr hu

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
variable {n b k x : ℕ} {V : Block n} {P : Finset (Block n)} {u r t : ℝ}

theorem combined (x k : ℕ) {t : ℝ} (ht : 4 ≤ t)
    (F : Bool → I → ℝ) (hf : ∀ i j, 0 ≤ F i j)
    (hi : Fintype.card I = k)
    {l h : ℝ} (hl : k*l ≤ t/4) (hh : k*h ≤ u*(x*r))
    (hsmall : ∀ j, F false j ≤ exp l) (hlarge : ∀ j, F true j ≤ exp h) :
    ∑ i, charge x u r i * ∏ j, F i j ≤ exp (t/2) := by
  have he (i : Bool) (z : ℝ) (hz : ∀ j, F i j ≤ exp z) :
      ∏ j, F i j ≤ exp (k*z) := by
    rw [exp_natCast_mul,← hi,← card_univ,← prod_const]
    exact prod_le_prod₀ (fun _ _ => hf _ _) (fun j _ => hz j)
  have hc : charge x u r true * ∏ j, F true j ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (he _ _ hlarge) (by simp [charge,(exp_pos _).le])) ?_
    simp only [charge,↓reduceIte,← exp_add,exp_le_one_iff]
    linarith
  have hd : charge x u r false * ∏ j, F false j ≤ exp (t/4) := by
    simp only [charge,Bool.false_eq_true,↓reduceIte,one_mul]
    exact (he _ _ hsmall).trans (exp_le_exp.mpr hl)
  rw [Fintype.sum_bool]
  have hz : 2 ≤ exp (t/4) := by linarith [add_one_le_exp (t/4)]
  rw [show t/2 = t/4+t/4 by ring,exp_add]
  nlinarith
end Slots
namespace Slots
open Residue
variable {n b k : ℕ} {V : Block n} {u r t : ℝ} {Y : Finset (Label n b)}

def sparse (H : ER.Edges n) (V : Block n) (b k : ℕ) (a : Block n → ℕ) :=
  ∀ P ∈ parts V b k, ∀ S : P → Block n, (∀ i, S i ∈ supports H V) →
    (↑(univ : Finset P) : Set P).PairwiseDisjoint S →
    (∀ i, (S i).card < b) → 1000*(∑ i, a (S i)) ≤ 255*V.card

def weight (H : ER.Edges n) (V : Block n) (u r : ℝ) (a : Block n → ℕ) (i : Bool)
    (j : ℕ) := factor (supports H V) j (activity H 2) (price V.card u r a i)

theorem criterion (hx : 0 < V.card) (hr : r ≤ 1/2) (hu : 0 ≤ u) (ht : 4 ≤ t)
    (a : Block n → ℕ) (ha : ∀ S, a S ≤ S.card)
    (hs : sparse (Zigzag.holes Y) V b k a)
    {l h : ℝ} (hl : k*l ≤ t/4) (hh : k*h ≤ u*(V.card*r))
    (hsmall : ∀ j ∈ Ico 1 b, weight (Zigzag.holes Y) V u r a false j ≤ exp l)
    (hlarge : ∀ j ∈ Ico 1 b, weight (Zigzag.holes Y) V u r a true j ≤ exp h) :
    Residue.control Y V k (t/2) := by
  let H := Zigzag.holes Y
  have he (S) (hS : S ∈ supports H V) := mem_powerset.mp (mem_filter.mp hS).1
  have hp (i) (S : Block n) : 0 ≤ price V.card u r a i S := by unfold price;split <;> positivity
  have hw (S) : 0 ≤ activity H 2 S := activity_nn (by norm_num) S
  refine sufficient Y V k (t/2) (supports H V) _ (fun _ => 1) (charge V.card u r)
    (price V.card u r a) he hw (fun _ => zero_le_one) (fun i => by unfold charge; split <;> positivity)
    hp ?_ ?_ (fun _ hP σ => single _ σ hP)
  · intro P hP S hS σ hσ
    have hd := admissible hP σ hσ
    refine denominator hx hr hu a ha S (fun i => he _ (hS i)) hd (hs P hP S hS hd ?_)
    intro i
    have hc : (S i).card ≤ i.val.card :=
      card_le_card_of_injOn (move σ) (fun x hx => hσ i x hx) (move σ).injective.injOn
    exact hc.trans_lt (mem_Ico.mp (mem_filter.mp
      (mem_powerset.mp (mem_filter.mp hP).1 i.property)).2).2
  intro P hP
  have hd (i : P) := (mem_filter.mp (mem_powerset.mp (mem_filter.mp hP).1 i.property)).2
  simp only [one_mul]
  refine combined V.card k ht (fun j (i : P) => weight H V u r a j i.val.card) ?_
    ((Fintype.card_coe _).trans (mem_filter.mp hP).2.1) hl hh
    (fun i => hsmall _ (hd i)) (fun i => hlarge _ (hd i))
  exact fun j i => sum_nonneg fun S _ =>
    mul_nonneg (mul_nonneg (hw S) (by positivity)) (hp j S)
end Slots
#print axioms Slots.criterion

end Response.Zigzag.Replica
end
