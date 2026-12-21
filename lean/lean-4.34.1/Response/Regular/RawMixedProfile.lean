module

public import Response.Regular.NormalizedMixed
public import Response.Regular.WildRawHard
public import Response.Regular.WildUpper
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p t : ℝ} {d : ℕ}
variable {H : Labels C → Labels C → ℝ}

theorem raw_mixed_profile (ht : 0 < t) (hb : t ≤ 1/10^20)
    (fine : FineBalance (Fintype.card C) d p) (shift : ShiftBounds H p t)
    (data : PreparedTest H p d)
    (sharp : SharpMargins (out H) (Fintype.card C))
    (a : Labels C) (soft : hardPair a = false) :
    let k := Fintype.card C
    let J := tensor (C:=C) (q p k) p
    let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
    MixedProfile a (fun x => letterBase p a x*T a x) (out H) k := by
  intro k J T
  let m := rawRow (cappedTable H J t) H J (pairPort p) (tinyRow H) a
  let y := fun b => J a b*out H b
  obtain ⟨hk,hp,hh,_,hq,_,_,_,_⟩ := shift
  obtain ⟨bl,er,ec,unit,s,ready⟩ := data
  have hl : p < 1 := by linarith
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have qp : 0 ≤ q p (Fintype.card C) := by linarith
  have ht' : t ≤ 1/2 := by linarith
  have nr := out_nn s.hx
  have cap (b) := (tensor_range hp.le hl qp a b).2.1.trans fine.cap
  have pb := port_bounds h bl
  have rows (i) := (er i).trans_le (pb i)
  have cols (i) := (ec i).trans_le (pb i)
  have rp (i : Labels C) : out H i ≤ 2/(Fintype.card C:ℝ) :=
    (Finset.single_le_sum (f:=fun j => out H (i.1,j)) (fun _ _ => nr _)
      (Finset.mem_univ i.2)).trans (rows i.1)
  have p8 : 2/(Fintype.card C:ℝ) ≤ 1/8 := (div_le_iff₀ h).mpr (by linarith)
  have p4 : 2/(Fintype.card C:ℝ) ≤ 4/(Fintype.card C:ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) h.le
  have ok (w : tinyRow H a = false) : 0 < out H a := by
    have z : 0 < (Fintype.card C:ℝ)-1 := by linarith
    exact lt_of_lt_of_le (by unfold tiny; positivity) (le_of_not_gt (of_decide_eq_false w))
  have nm : ∀ b, 0 ≤ m b := (raw_profile s ht ht' ready a ok).1
  have off (b) : J a b * out H a ≤ 1/10^20 * softCut k := by
    refine (mul_le_mul_of_nonneg_right ((cap b).trans (by norm_num : (1:ℝ)+1/10^20 ≤ 2))
      (nr a)).trans (le_trans ?_ fine.discount)
    linarith only [mul_le_mul_of_nonneg_left (rp a) (by norm_num : (0:ℝ) ≤ 2),
      show 2*(2/(Fintype.card C:ℝ))=4/(Fintype.card C:ℝ) by ring]
  obtain ⟨lo,rest⟩ := capped_soft_row s ht ht' ready (by linarith) (by norm_num) soft off
  have hard := wild_raw_hard s ht hb ready (by linarith) soft
  have l := hard_normalizer a hp.le hl hq nr unit (fun i => (rows i).trans p8)
    (fun i => (cols i).trans p8) nm lo
  have bound := (row_error_bound s.hx s.jp
    (fun i j => (tensor_range hp.le hl qp i j).2.1.trans
      (fine.cap.trans (by norm_num : (1:ℝ)+1/10^20 ≤ 2))) unit a).2
  have u := wild_upper (m:=m) (y:=y) fine.large bound nr unit
    (fun b => mul_nonneg (s.jp a b) (nr b)) ((rows none).trans p4) ((cols none).trans p4)
    (fun i => mul_le_mul_of_nonneg_right (cap i) (nr i))
    (fun b g => (hard b g).2) rest
  have eq : (fun x => letterBase p a x*T a x) = normalized m := by
    funext i
    unfold T normalized budgetFactor
    rw [← mul_div_assoc]; rfl
  rw [eq]
  exact mixed_profile h hp.le hl qp fine.floor fine.cap nr nm sharp l u hard

end Response.Regular
