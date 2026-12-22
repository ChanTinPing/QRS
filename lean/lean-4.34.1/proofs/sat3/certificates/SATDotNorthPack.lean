module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! Exact signed row dot by one big multiplication: the middle base-B
coefficient is the dot product. A coarse n²-product bound is sufficient
to rule out any carry from lower coefficients. -/
namespace Response.SATSign.Middle.NorthFinite.Pack
open Finset
variable {n k : ℕ}

def forward (B : ℕ) (a : Fin n→ℕ) : ℕ := ∑ i, a i*B^i.val
def reverse (B : ℕ) (a : Fin (k+1)→ℕ) : ℕ := ∑ i, a i*B^(k-i.val)
def digit (B p i : ℕ) : ℕ := (p/B^i)%B

private def below (B : ℕ) (a b : Fin (k+1)→ℕ) : ℕ :=
  ∑ i,∑ j, if i.val<j.val then a i*b j*B^(i.val+(k-j.val)) else 0

private def above (B : ℕ) (a b : Fin (k+1)→ℕ) : ℕ :=
  ∑ i,∑ j, if j.val<i.val then a i*b j*B^(i.val-j.val-1) else 0

private theorem product_terms (B : ℕ) (a b : Fin (k+1)→ℕ) (i j : Fin (k+1)) :
    (a i*B^i.val)*(b j*B^(k-j.val)) =
      (if i.val<j.val then a i*b j*B^(i.val+(k-j.val)) else 0)+
      B^k*(if j=i then a i*b j else 0)+
      B^(k+1)*(if j.val<i.val then a i*b j*B^(i.val-j.val-1) else 0) := by
  rcases lt_trichotomy i.val j.val with hil|heq|hjl
  · have hji : ¬j.val<i.val := not_lt_of_ge hil.le
    have hij : j≠i := fun h=> (Nat.ne_of_lt hil) (congrArg Fin.val h.symm)
    simp only [hil,hji,hij,ite_true,ite_false,mul_zero,add_zero]
    rw [pow_add]
    ring
  · have h : i=j := Fin.ext heq
    subst j
    simp only [lt_self_iff_false,ite_false,ite_true,mul_zero,zero_add,add_zero]
    have hi : i.val≤k := Nat.le_of_lt_succ i.isLt
    have hk : i.val+(k-i.val)=k := Nat.add_sub_of_le hi
    calc
      _ = (a i*b i)*B^(i.val+(k-i.val)) := by rw [pow_add]; ring
      _ = _ := by rw [hk,mul_comm]
  · have hij : ¬i.val<j.val := not_lt_of_ge hjl.le
    have hji : j≠i := fun h=>(Nat.ne_of_lt hjl) (congrArg Fin.val h)
    simp only [hij,hjl,hji,ite_false,ite_true,mul_zero,zero_add]
    have hk : i.val+(k-j.val)=k+1+(i.val-j.val-1) := by omega
    calc
      _ = a i*b j*B^(i.val+(k-j.val)) := by rw [pow_add]; ring
      _ = _ := by rw [hk,pow_add]; ring

private theorem mul_decompose (B : ℕ) (a b : Fin (k+1)→ℕ) :
    forward B a*reverse B b =
      below B a b + B^k*(∑ i,a i*b i)+B^(k+1)*above B a b := by
  have hProd : forward B a*reverse B b = ∑ i,∑ j,(a i*B^i.val)*(b j*B^(k-j.val)) := by
    unfold forward reverse
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have h : (∑ i,∑ j,(a i*B^i.val)*(b j*B^(k-j.val))) =
      (∑ i,∑ j,((if i.val<j.val then a i*b j*B^(i.val+(k-j.val)) else 0)+
        B^k*(if j=i then a i*b j else 0)+
        B^(k+1)*(if j.val<i.val then a i*b j*B^(i.val-j.val-1) else 0))) :=
    sum_congr rfl fun i _=>sum_congr rfl fun j _=>product_terms B a b i j
  rw [hProd,h]
  unfold below above
  simp only [sum_add_distrib,←mul_sum]
  have he (i : Fin (k+1)) : (∑ j,if j=i then a i*b j else 0)=a i*b i := by
    rw [sum_ite_eq',ite_eq_left (mem_univ i)]
  simp only [he]

private theorem no_carry_below {B K : ℕ} (hB : 0<B) (a b : Fin (k+1)→ℕ)
    (hprod : ∀ i j,a i*b j≤K) (hcap : (k+1)^2*K<B) :
    below B a b < B^k := by
  by_cases hk : k=0
  · subst k
    have hn (i j : Fin (0+1)) : ¬i.val<j.val := by omega
    unfold below
    simp only [hn,ite_false,sum_const_zero,pow_zero,Nat.zero_lt_one]
  unfold below
  have h1 (i j : Fin (k+1)) :
      (if i.val<j.val then a i*b j*B^(i.val+(k-j.val)) else 0) ≤
        K*B^(k-1) := by
    split_ifs with h
    · have hk' : i.val+(k-j.val)≤k-1 := by omega
      exact Nat.mul_le_mul (hprod i j) (Nat.pow_le_pow_right hB hk')
    · exact Nat.zero_le _
  have h2 := sum_le_sum (s:=univ) fun i _=>sum_le_sum (s:=univ) fun j _=>h1 i j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h2
  have he : (k+1)*((k+1)*(K*B^(k-1)))=((k+1)^2*K)*B^(k-1) := by ring
  rw [he] at h2
  refine h2.trans_lt ?_
  have hpow : 0<B^(k-1) := Nat.pow_pos hB
  have ht := Nat.mul_lt_mul_of_pos_right hcap hpow
  have hEq : B*B^(k-1)=B^k := by
    calc
      _ = B^(k-1)*B := Nat.mul_comm _ _
      _ = B^(k-1+1) := (pow_succ _ _).symm
      _ = _ := by rw [show k-1+1=k by omega]
  exact ht.trans_le hEq.le

theorem middle_digit_dot {B K : ℕ} (hB : 0<B) (a b : Fin (k+1)→ℕ)
    (hprod : ∀ i j,a i*b j≤K) (hcap : (k+1)^2*K<B) :
    digit B (forward B a*reverse B b) k = ∑ i,a i*b i := by
  have hLo := no_carry_below hB a b hprod hcap
  have hD : (∑ i,a i*b i)<B := by
    have ha : (∑ i,a i*b i) ≤ (k+1)*K := by
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
        (sum_le_sum (s:=univ) fun i _=>hprod i i)
    have he : k+1≤(k+1)^2 := by nlinarith only [show 0≤k from Nat.zero_le k]
    exact (ha.trans (Nat.mul_le_mul_right K he)).trans_lt hcap
  unfold digit
  rw [mul_decompose]
  have e : below B a b+B^k*(∑ i,a i*b i)+B^(k+1)*above B a b =
      below B a b+B^k*((∑ i,a i*b i)+B*above B a b) := by rw [pow_succ]; ring
  rw [e,Nat.add_mul_div_left _ _ (Nat.pow_pos hB),Nat.div_eq_of_lt hLo,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hD]

theorem pack_digits_mod {B : ℕ} (hB : 0<B) (z n : ℕ) :
    forward B (fun i : Fin n=>digit B z i.val)=z % B^n := by
  induction n with
  | zero => simp [forward,Nat.mod_one]
  | succ n ih =>
    unfold forward at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    let p:=B^n
    have hp : 0<p := Nat.pow_pos hB
    have h01 : z = z%p + (z/p%B)*p + (z/p/B)*(p*B) := by
      calc
        _ = z%p+(z/p)*p := (Nat.mod_add_div' z p).symm
        _ = z%p+((z/p)%B+((z/p)/B)*B)*p :=
          congrArg (fun q => z%p+q*p) (Nat.mod_add_div' (z/p) B).symm
        _ = _ := by ring
    have hj : z%p+(z/p%B)*p < p*B := by
      calc
        _ < p+(z/p%B)*p := Nat.add_lt_add_right (Nat.mod_lt z hp) _
        _ = (z/p%B+1)*p := by ring
        _ ≤ B*p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt (Nat.mod_lt _ hB))
        _ = _ := Nat.mul_comm _ _
    change z%p + (z/p%B)*p = z%B^(n+1)
    rw [pow_succ,show B^n=p from rfl]
    conv_rhs => rw [h01,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]

theorem pack_reverse_digits_mod {B : ℕ} (hB : 0<B) (z k : ℕ) :
    reverse B (fun i : Fin (k+1)=>digit B z (k-i.val))=z % B^(k+1) := by
  rw [← pack_digits_mod hB z (k+1)]
  unfold forward reverse
  let e : Fin (k+1) ≃ Fin (k+1) := Fin.revPerm
  calc
    _ = ∑ i, (fun j : Fin (k+1) => digit B z j.val*B^j.val) (e i) := by
      apply sum_congr rfl
      intro i _
      have he : (e i).val=k-i.val := by
        change i.rev.val=k-i.val
        rw [Fin.val_rev]
        omega
      simp only [he]
    _ = _ := Equiv.sum_comp e (fun j : Fin (k+1) => digit B z j.val*B^j.val)

def shiftedNat {ι : Type} (a : ι→ℤ) (off : ℕ) (i : ι) : ℕ :=
  (a i+(off:ℤ)).toNat

theorem shifted_dot_decode {I : Type} [Fintype I] (a : I→ℤ) (x : I→ℕ) (off : ℕ)
    (ha : ∀ i,0≤a i+(off:ℤ)) :
    ((∑ i,shiftedNat a off i*x i:ℕ):ℤ)-(off:ℤ)*(∑ i,(x i:ℤ)) =
      ∑ i,a i*(x i:ℤ) := by
  push_cast
  simp_rw [shiftedNat,Int.toNat_of_nonneg (ha _)]
  simp only [add_mul,sum_add_distrib,←mul_sum]
  ring

#print axioms middle_digit_dot
#print axioms pack_digits_mod
#print axioms pack_reverse_digits_mod
#print axioms shifted_dot_decode
end Response.SATSign.Middle.NorthFinite.Pack
