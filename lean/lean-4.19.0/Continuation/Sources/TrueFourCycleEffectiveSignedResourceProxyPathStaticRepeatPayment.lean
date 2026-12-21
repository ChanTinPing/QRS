module

public import TrueFourCycleEffectiveSignedResourceProxyPathStaticWordRepeat
public import TrueFourCycleEffectiveOccupiedRepeatPositionsPayment
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix
open scoped Classical BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 8500000 in
/-- In a repeated label sector one loop can be flattened while
the other pays one entry. The literal physical mask is D*A
and contributes the single factor D outside the loop estimate. -/
theorem effective_proxy_static_repeat_pair_payment
    (A : Matrix I I ℝ) (K L i j : ℕ) (hij : i+j≤L) (hj : 0<j)
    (hLong : 2*K≤L+1) {D p q d : ℝ} (hD : 0≤D)
    (hp : 1≤p) (hq : 0≤q) (hd : 0≤d)
    (hRow : ∀ u,rowAbs A u≤p) (hCol : ∀ v,columnAbs A v≤p)
    (hEntry : ∀ u v,|A u v|≤q) (hFlat : ∀ u v,|(A^K) u v|≤d) :
    |∑ u : I,∑ y : Fin L→I,
      if (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i,by omega⟩=(Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i+j,by omega⟩ then
        (D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (Fin.last L)) u)*effectiveProxyStaticWordWeight A u y else 0|≤
      D*(Fintype.card I:ℝ)*d*q*p^(L+1) := by
  let xs := List.replicate L ()
  let W : Unit→Matrix I I ℝ := fun _=>A
  have hProd (ys : List Unit) : (ys.map W).prod=A^ys.length := by
    induction ys with
    | nil => simp
    | cons x xs h =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ',W,h]
  have hPay := effective_occupied_repeat_positions_payment
    (fun _ : Unit=>true) W K 0 i j xs () hp hq hd
    (by simpa [xs] using hij) hj (by simpa [xs] using hLong)
    (by simp)
    (fun _ _=>hRow) (fun _ _=>hCol) (fun _ _=>hEntry)
    (fun ys h _ u v=>by rw [hProd,h];exact hFlat u v)
  have hEq : (∑ u : I,∑ y : Fin L→I,
      if (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i,by omega⟩=(Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i+j,by omega⟩ then
        (D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (Fin.last L)) u)*effectiveProxyStaticWordWeight A u y else 0)=
      D*(∑ u : I,∑ y : Fin L→I,
      if (Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i,by omega⟩=(Fin.cons (α:=fun _ : Fin (L+1) => I) u y) ⟨i+j,by omega⟩ then
        A ((Fin.cons (α:=fun _ : Fin (L+1) => I) u y) (Fin.last L)) u*effectiveProxyStaticWordWeight A u y else 0) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro y _
    split <;> simp_all only [if_true,if_false,mul_zero,mul_assoc]
  rw [hEq,abs_mul,abs_of_nonneg hD,effective_proxy_static_repeat_closed_exact A L i j hij]
  have hX : xs.map W=List.replicate L A := by unfold xs W;simp
  rw [hX] at hPay
  change |(∑ u,∑ v,∑ b,A v u*effectiveWalkRepeatPair (List.replicate L A) i j b u v)|≤
    (Fintype.card I:ℝ)*d*q*p^(xs.length+1) at hPay
  simpa only [xs,List.length_replicate,mul_assoc] using mul_le_mul_of_nonneg_left hPay hD

#print axioms effective_proxy_static_repeat_pair_payment
end
end JSP960.TrueFourCycle
