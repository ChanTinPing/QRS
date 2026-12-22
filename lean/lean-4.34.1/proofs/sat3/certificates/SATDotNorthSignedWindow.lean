module

public import SATDotNorthSignedRows
@[expose] public section

/-! Product checks and one scalar certificate per row imply the signed
window bound on every real point of the original North score. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Set Finset Real

variable {I : Type} [Fintype I]

structure RayProducts (A : I → I → ℤ) (c p m row tot dif : I → ℤ) : Prop where
  center : ∀ i, row i = ∑ j, A i j * c j
  total : ∀ i, tot i = ∑ j, |A i j| * (p j + m j)
  delta : ∀ i, dif i = ∑ j, A i j * (p j - m j)

theorem RayProducts.flip {A : I → I → ℤ} {c p m row tot dif : I → ℤ}
    (h : RayProducts A c p m row tot dif) : RayProducts A c m p row tot (-dif) := by
  refine ⟨h.center,fun i => ?_,fun i => ?_⟩
  · rw [h.total]
    exact sum_congr rfl fun j _ => by rw [add_comm (p j)]
  rw [Pi.neg_apply,h.delta,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- A row at scales Y (state and kernel), C (price) and J (bill).
The raw matrix products and ray weights are integers, not divided inputs.
r is the loss parameter, not the complementary coefficient b. -/
def DecodedRayRow (r : ℝ) (Y C J n v price row tot dif t lo hi p m fixed fee : ℤ) : Prop :=
  RayRowTest r (decodeZ Y n) (1/(v:ℝ)) (decodeZ C price) (decodeZ (Y*Y) row)
    (decodeZ Y t) (decodeZ Y lo) (decodeZ Y hi) p m
    (rayHeight Y tot dif p) (rayHeight Y tot (-dif) m) (decodeZ J fixed) (decodeZ J fee)

theorem signed_window_upper {A : I → I → ℤ}
    {t p m row tot dif n v price lo hi fixed fee : I → ℤ} {Y C J : ℤ} {r K : ℝ}
    (hY : 0 < Y) (hr : 1/2 < r) (hr' : r ≤ 1) (hs : ∀ i j, A i j = A j i)
    (hprod : RayProducts A t p m row tot dif)
    (h : ∀ i, DecodedRayRow r Y C J (n i) (v i) (price i) (row i) (tot i) (dif i)
       (t i) (lo i) (hi i) (p i) (m i) (fixed i) (fee i))
    (x : I → ℝ) (hx : ∀ i, x i ∈ Icc (decodeZ Y (lo i)) (decodeZ Y (hi i))) :
    score (fun i j => decodeZ Y (A i j)) (fun i => decodeZ C (price i))
      (fun i => 1/(v i:ℝ)) (fun i => decodeZ Y (n i)) r K x ≤
        K + decodeZ J (∑ i, fixed i) + decodeZ J (∑ i, fee i) := by
  have hP (i : I) := ray_height_product hY A p m i (hprod.total i) (hprod.delta i)
  have hM (i : I) := ray_height_product hY A m p i (hprod.flip.total i) (hprod.flip.delta i)
  have decSum (z : I → ℤ) : decodeZ J (∑ i, z i) = ∑ i, decodeZ J (z i) := by
    simp only [decodeZ,Int.cast_sum,sum_div]
  rw [decSum fixed,decSum fee]
  exact signed_rows_upper (fun i j => decodeZ Y (A i j)) _ _ _ r K
    (fun i => decodeZ Y (t i)) (fun i => decodeZ Y (lo i)) (fun i => decodeZ Y (hi i))
    (fun i => (p i:ℝ)) (fun i => (m i:ℝ)) (fun i => rayHeight Y (tot i) (dif i) (p i))
    (fun i => rayHeight Y (tot i) (-(dif i)) (m i)) _ _ (fun i => decodeZ (Y*Y) (row i))
    (fun i j => by rw [hs i j]) hr hr' (fun i => ray_center_product A t i (hprod.center i))
    (fun i hi' => (hP i hi').le) (fun i hi' => (hM i hi').le) h x hx

#print axioms signed_window_upper
end Response.SATSign.Middle.NorthFinite
