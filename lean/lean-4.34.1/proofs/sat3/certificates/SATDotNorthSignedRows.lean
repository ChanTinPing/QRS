module

public import SATDotNorthSignedPieces
@[expose] public section

/-! Scalar row data with only finite tests. The two derivative directions
share a matrix product, a center and one upper bound on their fees. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Finset Real Set

/-- qv is the i-th component of Ac. sqLo and sqHi enclose the
center root; s, l, u are the breakpoints and their root enclosures. -/
structure RayRowTest (r n w p qv c lo hi rp rm hp hm fixed fee : ℝ) : Prop where
  hn : 0 < n
  hw : 0 ≤ w
  hl : 0 ≤ lo
  hc : lo ≤ c ∧ c ≤ hi
  np : 0 ≤ rp
  nm : 0 ≤ rm
  zp : c < hi → 0 < rp
  zm : lo < c → 0 < rm
  hf : 0 ≤ fee
  data : ∃ L U : ℝ, n ≤ L ∧ Bracket n c L U ∧
    c*qv - w*loss r L n - p*c ≤ fixed ∧
    ∃ (N : ℕ) (s l u : ℕ → ℝ), s 0 = lo ∧ s (N+1) = hi ∧
      ∀ j ≤ N, RayPiece r n w (2*qv-p) c hp hm fee L U
        (s j) (s (j+1)) (l j) (u j) (l (j+1)) (u (j+1))

theorem RayRowTest.center {r n w p qv c lo hi rp rm hp hm fixed fee : ℝ}
    (h : RayRowTest r n w p qv c lo hi rp rm hp hm fixed fee) (hr : 1/2 < r) :
    c*qv - w*yLoss r n c - p*c ≤ fixed := by
  obtain ⟨L,U,hL,hM,hc,_⟩ := h.data
  have hl := mul_le_mul_of_nonneg_left (yLoss_center_lower hr.le h.hn.le hL hM.sound.1) h.hw
  linarith only [hl,hc]

theorem RayRowTest.support {r n w p qv c lo hi rp rm hp hm fixed fee : ℝ}
    (h : RayRowTest r n w p qv c lo hi rp rm hp hm fixed fee) (hr : 1/2 < r) (hr' : r ≤ 1) :
    ∀ y ∈ Icc lo hi, y ≠ c → RayTest r n w (2*qv-p) c y hp hm fee := by
  obtain ⟨L,U,hL,hM,_,N,s,l,u,h₀,h₁,hpce⟩ := h.data
  rw [← h₀, ← h₁]
  exact ray_chain hr hr' h.hn h.hw hL hM s l u N hpce

variable {I : Type} [Fintype I]

theorem signed_rows_upper (A : I → I → ℝ) (p w n : I → ℝ) (r K : ℝ)
    (c lo hi rp rm hp hm fixed fee qv : I → ℝ) (hA : ∀ i j, A i j = A j i)
    (hr : 1/2 < r) (hr' : r ≤ 1)
    (hq : ∀ i, qv i = ∑ j, A i j * c j)
    (dp : ∀ i, 0 < rp i → rayRow A rp rm i ≤ hp i * rp i)
    (dm : ∀ i, 0 < rm i → rayRow A rm rp i ≤ hm i * rm i)
    (h : ∀ i, RayRowTest r (n i) (w i) (p i) (qv i) (c i) (lo i) (hi i)
      (rp i) (rm i) (hp i) (hm i) (fixed i) (fee i))
    (x : I → ℝ) (hx : ∀ i, x i ∈ Icc (lo i) (hi i)) :
    score A p w n r K x ≤ K + (∑ i, fixed i) + ∑ i, fee i := by
  have hc (i : I) := (h i).hl.trans (h i).hc.1
  have h₁ := score_signed_upper A p w n r K c lo hi rp rm hp hm fee hA
    (fun i => (h i).np) (fun i => (h i).nm) (fun i => (h i).zp) (fun i => (h i).zm)
    dp dm (fun i => (h i).hw) (fun i => (h i).hf)
    (fun i => add_pos_of_pos_of_nonneg (pow_pos (h i).hn _) (hc i))
    (fun i => add_nonneg (sq_nonneg _) (h i).hl)
    (fun i => by unfold grad; rw [← hq i]; exact (h i).support hr hr') x hx
  have h₂ := sum_le_sum (s := univ) fun i _ => (h i).center hr
  have he : (∑ i, c i*qv i) = form A c := by
    unfold form
    apply sum_congr rfl
    intro i _
    rw [hq i,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp only [sum_sub_distrib,he] at h₂
  unfold score at h₁ ⊢
  linarith only [h₁,h₂]

/-- Scaled integer product projections used by verify_rays.py. -/
def rayHeight (Y T d r : ℤ) : ℝ := decodeZ (2*Y*r) (T+d)

theorem ray_center_product {Y : ℤ} (A : I → I → ℤ) (c : I → ℤ) (i : I)
    {z : ℤ} (h : z = ∑ j, A i j * c j) :
    decodeZ (Y*Y) z = ∑ j, decodeZ Y (A i j) * decodeZ Y (c j) := by
  unfold decodeZ
  rw [h]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun j _ => (div_mul_div_comm _ _ _ _).symm

theorem ray_height_product {Y : ℤ} (hY : 0 < Y) (A : I → I → ℤ) (p m : I → ℤ) (i : I)
    {T d : ℤ} (hT : T = ∑ j, |A i j| * (p j + m j))
    (hd : d = ∑ j, A i j * (p j - m j)) (h : 0 < (p i : ℝ)) :
    rayRow (fun j k => decodeZ Y (A j k)) (fun j => (p j : ℝ)) (fun j => (m j : ℝ)) i =
      rayHeight Y T d (p i) * (p i : ℝ) := by
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  unfold rayRow rayHeight decodeZ
  rw [hT,hd]
  push_cast
  rw [← sum_add_distrib, sum_div, sum_mul]
  apply sum_congr rfl
  intro j _
  rcases le_total (0:ℝ) (A i j) with ha|ha
  · have hx := div_nonneg ha hY'.le
    rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),abs_of_nonneg ha]
    field_simp
    ring
  have hx := div_nonpos_of_nonpos_of_nonneg ha hY'.le
  rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),abs_of_nonpos ha]
  field_simp
  ring

#print axioms signed_rows_upper
#print axioms ray_height_product
end Response.SATSign.Middle.NorthFinite
