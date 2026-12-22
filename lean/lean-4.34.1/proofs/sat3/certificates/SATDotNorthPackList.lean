module

public import SATDotNorthPack
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.Pack
open Finset
variable {n k : ℕ}

def encodeList (B : ℕ) : List ℕ→ℕ := List.foldr (fun x y=>x+B*y) 0

theorem encode_append (B : ℕ) (x y : List ℕ) :
    encodeList B (x++y) = encodeList B x+B^x.length*encodeList B y := by
  induction x with
  | nil => simp [encodeList]
  | cons a x ih =>
    simp only [List.cons_append, encodeList, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    rw [ih]
    ring

theorem encode_eq_forward (B : ℕ) (x : List ℕ) :
    encodeList B x=forward B (fun i : Fin x.length=>x[i]) := by
  induction x with
  | nil => simp [encodeList,forward]
  | cons a x ih =>
    unfold forward at ih ⊢
    change encodeList B (a::x) = ∑ i : Fin (x.length+1), (a::x)[i.val]*B^i.val
    rw [Fin.sum_univ_succ]
    simp only [encodeList,List.foldr_cons,Fin.val_zero,pow_zero,mul_one,List.getElem_cons_zero] at ih ⊢
    rw [ih,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    simp only [Fin.val_succ]
    rw [List.getElem_cons_succ, pow_succ]
    change B*(x[j.val]*B^j.val) = x[j.val]*(B^j.val*B)
    ring

theorem encode_reverse_eq (B : ℕ) (x : List ℕ) (hx : x.length=k+1) :
    encodeList B x.reverse=reverse B (fun i : Fin (k+1)=>x[i.val]'(hx.symm ▸ i.isLt)) := by
  rw [encode_eq_forward]
  unfold forward reverse
  let E : Fin (k+1) ≃ Fin x.reverse.length := finCongr (by simp [hx])
  rw [← Equiv.sum_comp E]
  rw [← Equiv.sum_comp Fin.revPerm]
  apply sum_congr rfl
  intro i _
  have he : (E (Fin.revPerm i)).val=k-i.val := by
    change i.rev.val=k-i.val
    rw [Fin.val_rev]
    omega
  simp only [he]
  congr 1
  change x.reverse[(E (Fin.revPerm i)).val]'((E (Fin.revPerm i)).isLt) = x[i.val]'(hx.symm ▸ i.isLt)
  rw [List.getElem_reverse]
  congr
  simp only [hx,he]
  omega

theorem binary_read_eq_digit (bits k p : ℕ) :
    Nat.shiftRight p (bits*k)%(2^bits)=digit (2^bits) p k := by
  change (p >>> (bits*k))%(2^bits)=(p/(2^bits)^k)%(2^bits)
  rw [Nat.shiftRight_eq_div_pow,pow_mul]

#print axioms encode_append
#print axioms encode_eq_forward
#print axioms binary_read_eq_digit
end Response.SATSign.Middle.NorthFinite.Pack
