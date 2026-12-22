module

public import SATDotNorthSignedScore
@[expose] public section

/-! Finite tests for the North signed certificate. Segment endpoints need not
be equally spaced or even distinct: integer subdivision floors are harmless. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Finset Real Set

theorem rayFee_eq {g E D : ℝ} (h : 0 ≤ D) :
    rayFee g E D = D * max 0 (g + max 0 E * D) := by
  unfold rayFee
  by_cases hg : 0 ≤ g
  · rw [max_eq_right hg,min_eq_left hg,zero_mul,add_zero]
    rcases le_total 0 E with he|he
    · rw [max_eq_right he,max_eq_right (mul_nonneg he (sq_nonneg _)),
        max_eq_right (add_nonneg hg (mul_nonneg he h))]
      ring
    rw [max_eq_left he,max_eq_left (mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _)),
      zero_mul,add_zero,add_zero,max_eq_right hg]
    ring
  have hgn := (not_le.mp hg).le
  rw [max_eq_left hgn,min_eq_right hgn,zero_mul,zero_add]
  rcases le_total 0 E with he|he
  · rw [max_eq_right he, mul_max_of_nonneg _ _ h,mul_zero]
    congr 1
    ring
  rw [max_eq_left he,zero_mul,add_zero,max_eq_left hgn,mul_zero]
  exact max_eq_left (add_nonpos (mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _))
    (mul_nonpos_of_nonpos_of_nonneg hgn h))

def Bracket (n y l u : ℝ) : Prop :=
  0 ≤ l ∧ 0 ≤ u ∧ l^2 ≤ n^2+y ∧ n^2+y ≤ u^2

theorem Bracket.sound {n y l u : ℝ} (h : Bracket n y l u) :
    l ≤ √(n^2+y) ∧ √(n^2+y) ≤ u :=
  ⟨(le_sqrt h.1 ((sq_nonneg _).trans h.2.2.1)).2 h.2.2.1,
   sqrt_le_iff.mpr ⟨h.2.1,h.2.2.2⟩⟩

def rawCurve (r n l u L U : ℝ) : ℝ :=
  ((r-1/3)*(l+L/2)-(1-r)*n^2/(2*L))/(u+U)^2

def shortFee (G H k D : ℝ) : ℝ := D * max 0 (G + max 0 (H-k) * D)

/-- Both ends supply lower and upper square root bounds. The root at the
common center has enclosure [L,U]. k is the unweighted curvature. -/
def RayPiece (r n w q c hp hm fee L U a b la ua lb ub : ℝ) : Prop :=
  Bracket n a la ua ∧ Bracket n b lb ub ∧
  ∃ k : ℝ, 0 ≤ k ∧ k ≤ rawCurve r n la ua L U ∧ k ≤ rawCurve r n lb ub L U ∧
    ((c ≤ a ∧ shortFee (q-w*lossSlope r L n) hp (w*k) (b-c) ≤ fee) ∨
     (b ≤ c ∧ shortFee (-(q-w*lossSlope r U n)) hm (w*k) (c-a) ≤ fee))

private theorem ray_curve {r n l u L U m M k : ℝ}
    (hr : 1/2 < r) (hr' : r ≤ 1) (hm : 0 ≤ m)
    (hL : 0 < L) (hML : L ≤ M) (hMU : M ≤ U) (hl : l ≤ m) (hu : m ≤ u)
    (hk : 0 ≤ k) (h : k ≤ rawCurve r n l u L U) :
    k*(m+M)^2 ≤ (r-1/3)*(m+M/2)-(1-r)*n^2/(2*M) := by
  apply curvature_outward (by linarith only [hr]) hr' hk hm hL hl hu hML hMU
  exact (le_div_iff₀ (pow_pos (add_pos_of_nonneg_of_pos (hm.trans hu)
    (hL.trans_le (hML.trans hMU))) 2)).mp h

theorem RayPiece.sound {r n w q c hp hm fee L U a b la ua lb ub y : ℝ}
    (h : RayPiece r n w q c hp hm fee L U a b la ua lb ub)
    (hr : 1/2 < r) (hr' : r ≤ 1) (hn : 0 < n) (hw : 0 ≤ w)
    (hl : n ≤ L) (hc : Bracket n c L U) (hy : y ∈ Icc a b) (hne : y ≠ c) :
    RayTest r n w q c y hp hm fee := by
  obtain ⟨ha,hb,k,hk,hka,hkb,hd⟩ := h
  obtain ⟨h₀,h₁⟩ := hc.sound
  obtain ⟨hal,hau⟩ := ha.sound
  obtain ⟨hbl,hbu⟩ := hb.sound
  have hA := ray_curve hr hr' (sqrt_nonneg _) (hn.trans_le hl) h₀ h₁ hal hau hk hka
  have hB := ray_curve hr hr' (sqrt_nonneg _) (hn.trans_le hl) h₀ h₁ hbl hbu hk hkb
  have hx := sqrt_le_sqrt (add_le_add_right hy.1 (n^2))
  have hz := sqrt_le_sqrt (add_le_add_right hy.2 (n^2))
  have hs := (lossSlope_strictOn hr hr' hn).monotoneOn
  rcases hd with ⟨hca,hfee⟩|⟨hbc,hfee⟩
  · have hp' := hca.trans hy.1
    refine ⟨_,_,k,b-c,q-w*lossSlope r L n,hk,hx,hz,hA,hB,?_,?_,?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hp')]
      exact sub_le_sub_right hy.2 _
    · rw [rayPick,ite_eq_left (sub_nonneg.mpr hp')]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hs hl (hl.trans h₀) h₀) hw) _
    rw [rayPick,ite_eq_left (sub_nonneg.mpr hp'),rayFee_eq (sub_nonneg.mpr (hp'.trans hy.2))]
    exact hfee
  have hm' := lt_of_le_of_ne (hy.2.trans hbc) hne
  refine ⟨_,_,k,c-a,-(q-w*lossSlope r U n),hk,hx,hz,hA,hB,?_,?_,?_⟩
  · rw [abs_of_neg (sub_neg.mpr hm'),neg_sub]
    exact sub_le_sub_left hy.1 _
  · rw [rayPick,ite_eq_right (not_le.mpr (sub_neg.mpr hm'))]
    exact neg_le_neg (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (hs (hl.trans h₀) (hl.trans (h₀.trans h₁)) h₁) hw) _)
  rw [rayPick,ite_eq_right (not_le.mpr (sub_neg.mpr hm')),
    rayFee_eq (sub_nonneg.mpr (hy.1.trans hm'.le))]
  exact hfee

theorem ray_chain {r n w q c hp hm fee L U : ℝ}
    (hr : 1/2 < r) (hr' : r ≤ 1) (hn : 0 < n) (hw : 0 ≤ w)
    (hl : n ≤ L) (hc : Bracket n c L U)
    (s l u : ℕ → ℝ) (N : ℕ)
    (hpce : ∀ j ≤ N, RayPiece r n w q c hp hm fee L U
      (s j) (s (j+1)) (l j) (u j) (l (j+1)) (u (j+1))) :
    ∀ y ∈ Icc (s 0) (s (N+1)), y ≠ c → RayTest r n w q c y hp hm fee := by
  induction N with
  | zero =>
    intro y hy hne
    exact (hpce 0 le_rfl).sound hr hr' hn hw hl hc hy hne
  | succ N ih =>
    intro y hy hne
    rcases le_total y (s (N+1)) with h|h
    · exact ih (fun j hj => hpce j (Nat.le_succ_of_le hj)) y ⟨hy.1,h⟩ hne
    exact (hpce (N+1) le_rfl).sound hr hr' hn hw hl hc ⟨h,hy.2⟩ hne

#print axioms ray_chain
end Response.SATSign.Middle.NorthFinite
