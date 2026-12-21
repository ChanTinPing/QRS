module

public import Response.Regular.RegularEnergy
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {V : Labels C → ℝ} {k U : ℝ}

theorem price_nonneg (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (I J : Finset (Option C)) :
    0 ≤ directPrice (rowShift p T a) I J ∧ 0 ≤ changedPrice p T a I J := by
  have l (v : Labels C → ℝ) : 0 ≤ selectedLine I v :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have c (v : Labels C → ℝ) : 0 ≤ selectedColumn J v :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e (v : Labels C → ℝ) : 0 ≤ selectedCells I J v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have m : 0 ≤ cellPrice p T a I J := mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (Finset.sum_nonneg fun _ _ => e _)
  exact ⟨add_nonneg (add_nonneg (l _) (c _)) (e _),
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (l _))
      (mul_nonneg (by norm_num) (c _))) (mul_nonneg (by norm_num) m)⟩

theorem both_moments (hk : 1 ≤ k) (hu : 0 ≤ U) (q : ℕ)
    (nv : ∀ i, 0 ≤ V i) (p : ℝ) (T : Labels C → Labels C → ℝ)
    (s : ∀ i, squareProfile (rowShift p T i) (150000*U*(V i)^2) (150000*(V i)^2))
    (a : Labels C) :
    let S := hardSet C
    let W := maskSize (reciprocalRoot k) V a
    let L := 10000*(1+(q:ℝ))*normFactor C q k U
    let P := directPrice (rowShift p T a)
    let Q := fun I J => 2*P I J + changedPrice p T a I J
    subMean S S (1/k) (shortSq q P) ≤ L*(V a)^2 ∧
      subMean S S (1/k) (shortSq q Q) ≤ L*W^2 := by
  intro S W L P Q
  have kp : 0 < k := by linarith
  have ny : 0 ≤ 1/k := by positivity
  have b := (short_direct ny q (rowShift p T a)).trans (base_moments hk hu q (s a))
  have c := (short_changed ny q p T a).trans (mask_moments hk hu q nv _ s a)
  have n := normFactor_pos C q kp hu
  have w : V a ≤ W := by
    unfold W maskSize
    linarith only [nv (none,a.2),nv (a.1,none),mul_nonneg (root_scale hk).1.le (nv (none,none))]
  have v := b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nv a) w 2) (by positivity))
  constructor
  · exact b.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) q]) n) (sq_nonneg _))
  · refine (short_add ny (short_mul ny 2 v) c).trans ?_
    unfold L W
    have e := mul_nonneg n (sq_nonneg (maskSize (reciprocalRoot k) V a))
    linarith only [e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) e]

end Response.Regular
