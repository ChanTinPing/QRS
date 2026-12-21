module

public import SATDotNorthCertificateCap00
public import SATDotNorthCertificateCap08
public import SATDotNorthCertificateCap16
public import SATDotNorthCertificateCap24
public import SATDotNorthCertificateCap32
public import SATDotNorthCertificateCap40
public import SATDotNorthCertificateCap48
public import SATDotNorthCertificateCap56
public import SATDotNorthCertificateSkew9800
public import SATDotNorthCertificateSkew9808
public import SATDotNorthCertificateSkew9816
public import SATDotNorthCertificateSkew9824
public import SATDotNorthCertificateSkew9832
public import SATDotNorthCertificateSkew9840
public import SATDotNorthCertificateSkew9848
public import SATDotNorthCertificateSkew9856
public import SATDotNorthCertificateSkew2800
public import SATDotNorthCertificateSkew2808
public import SATDotNorthCertificateSkew2816
public import SATDotNorthCertificateSkew2824
public import SATDotNorthCertificateSkew2832
public import SATDotNorthCertificateSkew2840
public import SATDotNorthCertificateSkew2848
public import SATDotNorthCertificateSkew2856
public import Mathlib.Tactic.FinCases
@[expose] public section

/-! Actual skew factors and total geometric price. These three
checks are independent of the 427 interior moment digits. -/
namespace Response.SATSign.Middle.NorthFinite.Arms
set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
open Finset

noncomputable section

lemma ceil_dom (x : ℕ) {d : ℕ} (hd : 0 < d) :
    (x:ℝ)/d ≤ ceilCharge x d := by
  simpa only [ceilCharge,Nat.cast_add,Nat.cast_one] using (div_nat x hd).2

private theorem finiteSum_lt_div {κ : Type*} (s : Finset κ) {f : κ → ℝ} {g : κ → ℕ}
    {a b r : ℕ} (hb : 0 < b) (hr : 0 < r) (hc : ∀ i ∈ s, f i * r ≤ g i)
    (h : (∑ i ∈ s, g i) * b < a * r) :
    ∑ i ∈ s, f i < (a:ℝ)/b := by
  have h' : ((↑((∑ i ∈ s, g i) * b) : ℝ)) < ↑(a * r) := Nat.cast_lt.mpr h
  simp only [Nat.cast_mul, Nat.cast_sum] at h'
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hscaled : (∑ i ∈ s, f i) * (b:ℝ) * (r:ℝ) < (a:ℝ) * (r:ℝ) := by
    calc
      _ = (∑ i ∈ s, f i * r) * b := by rw [mul_right_comm,sum_mul]
      _ ≤ (∑ i ∈ s, (g i:ℝ)) * b :=
        mul_le_mul_of_nonneg_right (sum_le_sum hc) hb'.le
      _ < _ := h'
  exact (lt_div_iff₀ hb').2 (lt_of_mul_lt_mul_right hscaled hr'.le)

lemma total_dom {f : Idx → ℝ} {g : Idx → ℕ} {a b : ℕ} (hb : 0 < b)
    (hc : ∀ i, f i * R ≤ g i) (h : total g * b < a * R) :
    ∑ i, f i < (a:ℝ)/b := by
  have he : total g = ∑ i, g i := by
    rw [Fintype.sum_prod_type]
    simp only [total,List.sum_ofFn]
  rw [he] at h
  have hR : 0 < R := pow_pos (by decide : 0 < (2:ℕ)) _
  generalize hr : R = r at hR hc h
  generalize hs : (univ : Finset Idx) = s at h ⊢
  exact finiteSum_lt_div (f := f) (g := g) (a := a) (b := b) (r := r)
    s hb hR (fun i _ => hc i) h

lemma cap_dom (i : Idx) : w i / (1-v i) * R ≤ capNat i := by
  have hd : 0 < scale^2*(den i - vn i) :=
    Nat.mul_pos (pow_pos scale_pos _) (Nat.sub_pos_of_lt (vn_lt i))
  have hs : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have hv : (vn i:ℝ) < den i := by exact_mod_cast vn_lt i
  have hd' : (0:ℝ) < den i := by exact_mod_cast den_pos i
  apply le_trans _ (ceil_dom _ hd)
  apply le_of_eq
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (vn_lt i).le]
  unfold w v
  rw [one_sub_div hd'.ne',div_div_eq_mul_div,div_mul_eq_mul_div]
  field_simp

lemma skew_dom (i : Idx) (n : ℕ) : w i * (2*v i/(1+v i))^n * R ≤ skewNat n i := by
  have hd : 0 < scale^2*(den i + vn i)^n :=
    Nat.mul_pos (pow_pos scale_pos _) (pow_pos (Nat.add_pos_left (den_pos i) _) _)
  have hd' : (0:ℝ) < den i := by exact_mod_cast den_pos i
  have hh : 2*v i/(1+v i) = (2*(vn i:ℝ))/(den i + (vn i:ℝ)) := by
    unfold v
    field_simp
  apply le_trans _ (ceil_dom _ hd)
  rw [hh,div_pow]
  unfold w
  push_cast
  rw [div_mul_div_comm,div_mul_eq_mul_div]
  exact le_of_eq (by ring)

set_option maxHeartbeats 0
set_option maxRecDepth 12000

private theorem total_eq_sum (g : Idx → ℕ) : total g = ∑ i, g i := by
  rw [Fintype.sum_prod_type]
  simp only [total,List.sum_ofFn]

private theorem total_lt_of_rows (g : Idx → ℕ) (bill : Fin 62 → ℕ) {q a b : ℕ}
    (hrow : ∀ i, rowTotal g i * q ≤ bill i * R)
    (hbill : (List.ofFn bill).sum * b < a * q) : total g * b < a * R := by
  have hsum : total g * q ≤ (List.ofFn bill).sum * R := by
    change (List.ofFn (rowTotal g)).sum * q ≤ (List.ofFn bill).sum * R
    rw [List.sum_ofFn, List.sum_ofFn, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hrow i)
  have hR : 0 < R := pow_pos (by decide : 0 < (2:ℕ)) _
  exact Nat.lt_of_mul_lt_mul_right (a := q) (show (total g * b) * q < (a * R) * q from
    calc
      (total g * b) * q = (total g * q) * b := Nat.mul_right_comm _ _ _
      _ ≤ ((List.ofFn bill).sum * R) * b := Nat.mul_le_mul_right _ hsum
      _ = ((List.ofFn bill).sum * b) * R := Nat.mul_right_comm _ _ _
      _ < (a * q) * R := Nat.mul_lt_mul_of_pos_right hbill hR
      _ = (a * R) * q := Nat.mul_right_comm _ _ _)
-- BEGIN GENERATED ROW CERTIFICATES

private theorem all_fin62 {P : Fin 62 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31)
    (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39)
    (h40 : P 40) (h41 : P 41) (h42 : P 42) (h43 : P 43) (h44 : P 44) (h45 : P 45) (h46 : P 46) (h47 : P 47)
    (h48 : P 48) (h49 : P 49) (h50 : P 50) (h51 : P 51) (h52 : P 52) (h53 : P 53) (h54 : P 54) (h55 : P 55)
    (h56 : P 56) (h57 : P 57) (h58 : P 58) (h59 : P 59) (h60 : P 60) (h61 : P 61)
    (i : Fin 62) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48
  · exact h49
  · exact h50
  · exact h51
  · exact h52
  · exact h53
  · exact h54
  · exact h55
  · exact h56
  · exact h57
  · exact h58
  · exact h59
  · exact h60
  · exact h61

private theorem capBill_valid (i : Fin 62) :
    rowTotal capNat i * 10^12 ≤ capBill i * R :=
  @all_fin62 (fun j => rowTotal capNat j * 10^12 ≤ capBill j * R)
    capBill_0 capBill_1 capBill_2 capBill_3 capBill_4 capBill_5 capBill_6 capBill_7
    capBill_8 capBill_9 capBill_10 capBill_11 capBill_12 capBill_13 capBill_14 capBill_15
    capBill_16 capBill_17 capBill_18 capBill_19 capBill_20 capBill_21 capBill_22 capBill_23
    capBill_24 capBill_25 capBill_26 capBill_27 capBill_28 capBill_29 capBill_30 capBill_31
    capBill_32 capBill_33 capBill_34 capBill_35 capBill_36 capBill_37 capBill_38 capBill_39
    capBill_40 capBill_41 capBill_42 capBill_43 capBill_44 capBill_45 capBill_46 capBill_47
    capBill_48 capBill_49 capBill_50 capBill_51 capBill_52 capBill_53 capBill_54 capBill_55
    capBill_56 capBill_57 capBill_58 capBill_59 capBill_60 capBill_61 i

private theorem capBill_total :
    (List.ofFn capBill).sum * 10 < 43 * 10^12 := by
  decide +kernel

private theorem skew98Bill_valid (i : Fin 62) :
    rowTotal (skewNat 98) i * 10^12 ≤ skew98Bill i * R :=
  @all_fin62 (fun j => rowTotal (skewNat 98) j * 10^12 ≤ skew98Bill j * R)
    skew98Bill_0 skew98Bill_1 skew98Bill_2 skew98Bill_3 skew98Bill_4 skew98Bill_5 skew98Bill_6 skew98Bill_7
    skew98Bill_8 skew98Bill_9 skew98Bill_10 skew98Bill_11 skew98Bill_12 skew98Bill_13 skew98Bill_14 skew98Bill_15
    skew98Bill_16 skew98Bill_17 skew98Bill_18 skew98Bill_19 skew98Bill_20 skew98Bill_21 skew98Bill_22 skew98Bill_23
    skew98Bill_24 skew98Bill_25 skew98Bill_26 skew98Bill_27 skew98Bill_28 skew98Bill_29 skew98Bill_30 skew98Bill_31
    skew98Bill_32 skew98Bill_33 skew98Bill_34 skew98Bill_35 skew98Bill_36 skew98Bill_37 skew98Bill_38 skew98Bill_39
    skew98Bill_40 skew98Bill_41 skew98Bill_42 skew98Bill_43 skew98Bill_44 skew98Bill_45 skew98Bill_46 skew98Bill_47
    skew98Bill_48 skew98Bill_49 skew98Bill_50 skew98Bill_51 skew98Bill_52 skew98Bill_53 skew98Bill_54 skew98Bill_55
    skew98Bill_56 skew98Bill_57 skew98Bill_58 skew98Bill_59 skew98Bill_60 skew98Bill_61 i

private theorem skew98Bill_total :
    (List.ofFn skew98Bill).sum * 1000000 < 8634 * 10^12 := by
  decide +kernel

private theorem skew28Bill_valid (i : Fin 62) :
    rowTotal (skewNat 28) i * 10^12 ≤ skew28Bill i * R :=
  @all_fin62 (fun j => rowTotal (skewNat 28) j * 10^12 ≤ skew28Bill j * R)
    skew28Bill_0 skew28Bill_1 skew28Bill_2 skew28Bill_3 skew28Bill_4 skew28Bill_5 skew28Bill_6 skew28Bill_7
    skew28Bill_8 skew28Bill_9 skew28Bill_10 skew28Bill_11 skew28Bill_12 skew28Bill_13 skew28Bill_14 skew28Bill_15
    skew28Bill_16 skew28Bill_17 skew28Bill_18 skew28Bill_19 skew28Bill_20 skew28Bill_21 skew28Bill_22 skew28Bill_23
    skew28Bill_24 skew28Bill_25 skew28Bill_26 skew28Bill_27 skew28Bill_28 skew28Bill_29 skew28Bill_30 skew28Bill_31
    skew28Bill_32 skew28Bill_33 skew28Bill_34 skew28Bill_35 skew28Bill_36 skew28Bill_37 skew28Bill_38 skew28Bill_39
    skew28Bill_40 skew28Bill_41 skew28Bill_42 skew28Bill_43 skew28Bill_44 skew28Bill_45 skew28Bill_46 skew28Bill_47
    skew28Bill_48 skew28Bill_49 skew28Bill_50 skew28Bill_51 skew28Bill_52 skew28Bill_53 skew28Bill_54 skew28Bill_55
    skew28Bill_56 skew28Bill_57 skew28Bill_58 skew28Bill_59 skew28Bill_60 skew28Bill_61 i

private theorem skew28Bill_total :
    (List.ofFn skew28Bill).sum * 1000000 < 39045 * 10^12 := by
  decide +kernel

-- END GENERATED ROW CERTIFICATES

theorem cap_total : ∑ i, w i / (1-v i) < 4.3 := by
  let f : Idx → ℝ := fun i => w i / (1-v i)
  let g : Idx → ℕ := capNat
  have hc : ∀ i, f i * R ≤ g i := cap_dom
  have hR : 0 < R := pow_pos (by decide : 0 < (2:ℕ)) _
  have hh : total g * 10 < 43 * R :=
    total_lt_of_rows g capBill capBill_valid capBill_total
  have h : (∑ i, g i) * 10 < 43 * R := (total_eq_sum g) ▸ hh
  change (∑ i, f i) < 4.3
  rw [show (4.3:ℝ) = ((43:ℕ):ℝ)/((10:ℕ):ℝ) by norm_num]
  generalize hf : f = f' at hc ⊢
  generalize hg : g = g' at hc h
  generalize hr : R = r at hR hc h
  generalize hs : (univ : Finset Idx) = t at h ⊢
  exact finiteSum_lt_div (f := f') (g := g') (a := 43) (b := 10) (r := r)
    t (by decide) hR (fun i _ => hc i) h

theorem skew98 : ∑ i, w i * (2*v i/(1+v i))^98 < 0.008634 := by
  let f : Idx → ℝ := fun i => w i * (2*v i/(1+v i))^98
  let g : Idx → ℕ := skewNat 98
  have hc : ∀ i, f i * R ≤ g i := fun i => skew_dom i 98
  have hR : 0 < R := pow_pos (by decide : 0 < (2:ℕ)) _
  have hh : total g * 1000000 < 8634 * R :=
    total_lt_of_rows g skew98Bill skew98Bill_valid skew98Bill_total
  have h : (∑ i, g i) * 1000000 < 8634 * R := (total_eq_sum g) ▸ hh
  change (∑ i, f i) < 0.008634
  rw [show (0.008634:ℝ) = ((8634:ℕ):ℝ)/((1000000:ℕ):ℝ) by norm_num]
  generalize hf : f = f' at hc ⊢
  generalize hg : g = g' at hc h
  generalize hr : R = r at hR hc h
  generalize hs : (univ : Finset Idx) = t at h ⊢
  exact finiteSum_lt_div (f := f') (g := g') (a := 8634) (b := 1000000) (r := r)
    t (by decide) hR (fun i _ => hc i) h

theorem skew28 : ∑ i, w i * (2*v i/(1+v i))^28 < 0.039045 := by
  let f : Idx → ℝ := fun i => w i * (2*v i/(1+v i))^28
  let g : Idx → ℕ := skewNat 28
  have hc : ∀ i, f i * R ≤ g i := fun i => skew_dom i 28
  have hR : 0 < R := pow_pos (by decide : 0 < (2:ℕ)) _
  have hh : total g * 1000000 < 39045 * R :=
    total_lt_of_rows g skew28Bill skew28Bill_valid skew28Bill_total
  have h : (∑ i, g i) * 1000000 < 39045 * R := (total_eq_sum g) ▸ hh
  change (∑ i, f i) < 0.039045
  rw [show (0.039045:ℝ) = ((39045:ℕ):ℝ)/((1000000:ℕ):ℝ) by norm_num]
  generalize hf : f = f' at hc ⊢
  generalize hg : g = g' at hc h
  generalize hr : R = r at hR hc h
  generalize hs : (univ : Finset Idx) = t at h ⊢
  exact finiteSum_lt_div (f := f') (g := g') (a := 39045) (b := 1000000) (r := r)
    t (by decide) hR (fun i _ => hc i) h

theorem V_cap (n : ℕ) : ∑ k ∈ range n, V k ≤ 4.3 := by
  unfold V
  rw [sum_comm]
  apply le_trans _ cap_total.le
  apply sum_le_sum
  intro i _
  rw [← mul_sum,div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (w_nonneg _)
  rw [le_div_iff₀ (sub_pos.mpr (v_mem i).2),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (v_mem i).1 _)

theorem V_shape : Minus.Decreasing V := by
  have hp (i : Idx) {s t : ℕ} (h : s ≤ t) : v i^t ≤ v i^s :=
    pow_le_pow_of_le_one (v_mem i).1 (v_mem i).2.le h
  have hgap (n : ℕ) : Minus.gap V n = ∑ i, (w i * (1-v i)) * v i^n := by
    unfold Minus.gap V
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  refine ⟨fun n => sum_nonneg (fun i _ => mul_nonneg (w_nonneg i)
    (pow_nonneg (v_mem i).1 n)),?_,?_⟩
  · intro s t h
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i h) (w_nonneg i)
  · intro s t h
    rw [hgap,hgap]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i h)
      (mul_nonneg (w_nonneg i) (sub_nonneg.mpr (v_mem i).2.le))

#print axioms skew98
#print axioms skew28
#print axioms V_cap
#print axioms V_shape
end
end Response.SATSign.Middle.NorthFinite.Arms
