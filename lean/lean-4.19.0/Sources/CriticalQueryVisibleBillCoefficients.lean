module

public import CriticalQueryActualCanonicalRareTail
public import CriticalQueryTruePoissonTrace
@[expose] public section

/-! Explicit coefficient bookkeeping for the true coarse report.
The dominant birth mode needs a squared signed error, whereas the old
slot errors and the active clipping enter only linearly. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample Poissonization
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]

def rankSlotDeviation (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (parts : J→List V) (c : ℝ) :=
  ∑ j : J,|weight (fun y=>codegreeOff G y x) (parts j)-c*(parts j).length|

omit [Fintype J] in
def rankRowClipping (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (U L : Finset V) : ℝ :=
  (((∑ z∈neighbors G x, hitsNat G L z)-(allMarked G x U L).card:ℕ):ℝ)

theorem true_visible_pop_bill_coefficients
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (U L : Finset V) (parts : J→List V) (m : ℕ)
    (q u c p C h D H Q W d : ℝ)
    (hu : 0≤u) (hc : 0≤c) (hC : 0≤C) (hh : 0<h) (hD : 0≤D) (hH : D<H)
    (hQ : 0≤q) (hQR : q≤Q)
    (hq : |q-u|≤d) (hPop : H≤(U.card:ℝ)) (hDeg : ((hostHits G x U).card:ℝ)≤D)
    (hLive : (L.card:ℝ)≤W) (hSlots : (∑ j,((parts j).length:ℝ))≤W) :
    visiblePopBill G x U L parts m q u c p C h ≤
      8*(D/(H-D))+4*D*Q^2+(Q*W*C+u*c*W)^2/h+
      (q*((hostHits G x U).card:ℝ)-(m:ℝ)*p)^2/h+
      2*Q*rankSlotDeviation G x parts c+2*d*c*W+4*Q*rankRowClipping G x U L := by
  let s : ℝ := (hostHits G x U).card
  let F := rankSlotDeviation G x parts c
  let R := rankRowClipping G x U L
  have hPos : 0<H-D := sub_pos.mpr hH
  have hU : H-D≤(U.card:ℝ)-s := sub_le_sub hPop hDeg
  have hq0 : 0≤Q := hQ.trans hQR
  have hs : 0≤s := Nat.cast_nonneg _
  have hd : 0≤d := (abs_nonneg _).trans hq
  have h1 : s/((U.card:ℝ)-s)≤D/(H-D) :=
    (div_le_div_of_nonneg_right hDeg (hPos.trans_le hU).le).trans
      (div_le_div_of_nonneg_left hD hPos hU)
  have h2 : s*q^2≤D*Q^2 := mul_le_mul hDeg (pow_le_pow_left₀ hQ hQR _) (by positivity) hD
  have hS : q*(L.card:ℝ)*C+u*c*(∑ j,((parts j).length:ℝ))≤Q*W*C+u*c*W := by
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul hQR hLive (Nat.cast_nonneg _) hq0) hC)
      (mul_le_mul_of_nonneg_left hSlots (mul_nonneg hu hc))
  have h3 : (q*(L.card:ℝ)*C+u*c*(∑ j,((parts j).length:ℝ)))^2/h≤(Q*W*C+u*c*W)^2/h :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hS _) hh.le
  have hF : 0≤F := sum_nonneg (fun _ _=>abs_nonneg _)
  have hR : 0≤R := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_right hQR hF
  have h5 : |q-u| * c*(∑ j,((parts j).length:ℝ))≤d*c*W :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq hc) hSlots (sum_nonneg fun _ _=>Nat.cast_nonneg _) (by positivity)
  have h6 := mul_le_mul_of_nonneg_right hQR hR
  change 8*(s/((U.card:ℝ)-s))+4*s*q^2+
    (q*s-(m:ℝ)*p)^2/h+(q*(L.card:ℝ)*C+u*c*(∑ j,((parts j).length:ℝ)))^2/h+
    2*(q*F+|q-u| * c*(∑ j,((parts j).length:ℝ))+2*q*R) ≤ _
  linarith [show 4*s*q^2≤4*(D*Q^2) by linarith only [h2]]

#print axioms true_visible_pop_bill_coefficients

omit [Fintype J] in
theorem true_visible_unmarked_lower_from_candidates {I : Type*} [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (U L : Finset V)
    (hx : x∉L) (bin : V→I) (C W s q q0 : ℝ) (hC : 0≤C)
    (hW : (L.card:ℝ)≤W) (hS : s≤((hostHits G x U).card:ℝ))
    (hCode : ∀ y∈L,codegreeOff G y x≤C) (hq : 0≤q0) (hRate : q0≤q) :
    let xs := (hostHits G x U).toList
    let col := fun j : Fin xs.length=>actualNeighborColor G x L bin (xs.get j)
    (s-W*C)*q0≤(bucketSize col none:ℝ)*q := by
  dsimp only
  let xs := (hostHits G x U).toList
  let col := fun j : Fin xs.length=>actualNeighborColor G x L bin (xs.get j)
  have hMark := actual_mark_bucket_mass_cap G x U L hx bin xs (nodup_toList _)
    (toList_toFinset _) C hCode 1 (by norm_num)
  simp only [one_mul,mul_one] at hMark
  have hTogether : (bucketSize col none:ℝ)+(∑ j : I,(bucketSize col (some j):ℝ)) =
      ((hostHits G x U).card:ℝ) := by
    have h := bucketSize_sum col
    rw [Fintype.sum_option] at h
    change bucketSize col none+∑ j : I,bucketSize col (some j)=xs.length at h
    exact_mod_cast h.trans (show xs.length=(hostHits G x U).card from length_toList _)
  have hKeep : s-W*C≤(bucketSize col none:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hW hC]
  exact mul_le_mul hKeep hRate hq (Nat.cast_nonneg _)

theorem shared_oracle_none_lower (r : ℕ) (p : ℝ) (hp : 0≤p)
    (slots : ℕ→J→ℕ) (width known : ℕ) (W T : ℝ)
    (hW : (∑ j,(slots (width-1) j:ℝ))≤W) (hM : T≤((r-known:ℕ):ℝ)) :
    T*p-(r:ℝ)*p^2*W≤visibleUpRates r p slots width known none := by
  have hM' := mul_le_mul_of_nonneg_right hM hp
  have hW' := mul_le_mul_of_nonneg_left hW
    (mul_nonneg (Nat.cast_nonneg r) (sq_nonneg p))
  have hx : T*p-(r:ℝ)*p^2*W≤((r-known:ℕ):ℝ)*p-
      ∑ j, (r:ℝ)*p^2*(slots (width-1) j:ℝ) := by
    rw [←mul_sum]
    exact sub_le_sub hM' hW'
  exact hx.trans (le_max_right _ _)

#print axioms true_visible_unmarked_lower_from_candidates
#print axioms shared_oracle_none_lower

end
end JSP960.CriticalQuery.Predictable
