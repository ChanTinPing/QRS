module

public import BookJointSurvivalCanonicalWheelGate
public import RemovalTerminalLawEarlyTrackingNormalizedUniform
@[expose] public section

/-! Non-live pair drift needs no new extension hierarchy once the live
rows are known. Both arms are live and the exact shared deletion
contributes at most one per open wedge. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem ordinary_empty_incidence_eq_wedges (T : Finset Offer) (g : Graph) (e : Edge) :
    ordinaryIncidence (ordinaryChoices T g ∅) e = (trackingWedges T g e).card := by
  apply congrArg Finset.card
  ext t
  simp [ordinaryChoices,trackingWedges,touches,Finset.mem_filter,and_assoc]

set_option maxHeartbeats 900000 in
theorem allPair_drift_from_live_corridor (T : Finset Offer) (g : Graph) (e : Edge)
    (D δ : ℝ) (hD : 0 < D) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1/2)
    (hm : g.toFinset.Nonempty) (hA : (ordinaryChoices T g ∅).Nonempty)
    (hRow : ∀ f ∈ g, (1-δ)*D ≤ ((trackingWedges T g f).card:ℝ) ∧
        ((trackingWedges T g f).card:ℝ) ≤ (1+δ)*D) :
    let m := (g.toFinset.card:ℝ)
    let C := ((allPairWedges T g e).card:ℝ)
    |trackedDrift T g ∅ e-6*C/m| ≤ (24*δ+6/D)*C/m := by
  classical
  let A := ordinaryChoices T g ∅
  let m := (g.toFinset.card:ℝ)
  let C := ((allPairWedges T g e).card:ℝ)
  let c := 3*(A.card:ℝ)/m
  have hm0 : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr hm)
  have hA0 : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hr (f : Edge) (hf : f ∈ g) :
      (1-δ)*D ≤ (ordinaryIncidence A f:ℝ) ∧ (ordinaryIncidence A f:ℝ) ≤ (1+δ)*D := by
    unfold A
    rw [ordinary_empty_incidence_eq_wedges]
    exact hRow f hf
  have hcSum :
      m*((1-δ)*D) ≤ 3*(A.card:ℝ) ∧ 3*(A.card:ℝ) ≤ m*((1+δ)*D) := by
    rw [←ordinaryIncidence_sum_eq T ∅ g]
    constructor
    · calc
        _ = ∑ _ ∈ g.toFinset, (1-δ)*D := by simp [m,nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun f hf => (hr f (List.mem_toFinset.mp hf)).1)
    · calc
        _ ≤ ∑ _ ∈ g.toFinset, (1+δ)*D := Finset.sum_le_sum (fun f hf => (hr f (List.mem_toFinset.mp hf)).2)
        _ = _ := by simp [m,nsmul_eq_mul]
  have hc : (1-δ)*D ≤ c ∧ c ≤ (1+δ)*D := by
    exact ⟨(le_div_iff₀ hm0).mpr (by nlinarith only [hcSum.1]),
      (div_le_iff₀ hm0).mpr (by nlinarith only [hcSum.2])⟩
  have hAr (f : Edge) (hf : f ∈ g) : |(ordinaryIncidence A f:ℝ)-c| ≤ 2*δ*D := by
    have hr' := hr f hf
    exact abs_le.mpr ⟨by linarith only [hr'.1,hc.2],by linarith only [hr'.2,hc.1]⟩
  let B := allPairWedges T g e
  let f (t : Offer) := (((ordinaryIncidence A (wedgeArm₁ e t):ℝ)-c) +
      ((ordinaryIncidence A (wedgeArm₂ e t):ℝ)-c) - (if t ∈ A then (1:ℝ) else 0))
  have hOne (t : Offer) (ht : t ∈ B) : |f t| ≤ 4*δ*D+1 := by
    obtain ⟨_,_,h1,h2⟩ := Finset.mem_filter.mp ht
    have h1' := abs_le.mp (hAr _ h1)
    have h2' := abs_le.mp (hAr _ h2)
    unfold f
    split
    · exact abs_le.mpr ⟨by linarith only [h1'.1,h2'.1],by linarith only [h1'.2,h2'.2]⟩
    · exact abs_le.mpr ⟨by linarith only [h1'.1,h2'.1],by linarith only [h1'.2,h2'.2]⟩
  have hAlo : m*D/6 ≤ (A.card:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-δ by linarith) hD.le) hm0.le
    linarith only [hcSum.1,hh]
  have hAB : |signedArmCorrection T ∅ g e| ≤ C*(4*δ*D+1) := by
    change |∑ t ∈ B, f t| ≤ _
    calc
      _ ≤ ∑ t ∈ B, |f t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ B, (4*δ*D+1) := Finset.sum_le_sum hOne
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,C,B]
  change |trackedDrift T g ∅ e-6*C/m| ≤ _
  rw [actual_tracking_signed_drift T ∅ g e hm hA]
  have hcancel : 6*C/m + signedArmCorrection T ∅ g e/(A.card:ℝ) - 6*C/m =
      signedArmCorrection T ∅ g e/(A.card:ℝ) := by ring
  rw [hcancel,abs_div,abs_of_pos hA0]
  calc
    _ ≤ C*(4*δ*D+1)/(A.card:ℝ) :=
      div_le_div_of_nonneg_right hAB hA0.le
    _ ≤ C*(4*δ*D+1)/(m*D/6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hAlo
    _ = _ := by field_simp [hD.ne',hm0.ne']; ring

theorem allPair_budget_from_live_corridor_numeric {C D δ m p pp N d : ℝ}
    (hm : 0 < m) (hp : 0 < p) (hpp : p/2 ≤ pp) (hN : 0 < N)
    (hD : D = N*p^2) (hD1 : 1 ≤ D) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1/2)
    (hC0 : 0 ≤ C) (hC : C ≤ 2*D)
    (h : |d-6*C/m| ≤ (24*δ+6/D)*C/m) :
    d ≤ (64*N)*p^2/m ∧
      |((6/m-9/m^2)*C-d)/(pp^2)| ≤ N/m*(72/m+192*δ+48/D) := by
  have hD0 : 0 < D := by linarith
  have hpp0 : 0 < pp := (show 0 < p/2 by positivity).trans_le hpp
  have hc : 0 ≤ 24*δ+6/D := by positivity
  have hDc : 0 ≤ 9/m+24*δ+6/D := by positivity
  have hC' : C/m ≤ 2*D/m := div_le_div_of_nonneg_right hC hm.le
  have hDi : 6/D ≤ 6 := (div_le_iff₀ hD0).mpr (by linarith)
  constructor
  · have hE := (abs_le.mp h).2
    have hB : (24*δ+6/D) ≤ 18 := by linarith
    calc
      _ ≤ 6*C/m+(24*δ+6/D)*C/m := by linarith only [hE]
      _ = (6+(24*δ+6/D))*(C/m) := by ring
      _ ≤ 24*(2*D/m) := mul_le_mul (by linarith) hC' (by positivity) (by norm_num)
      _ ≤ _ := by
        rw [hD]
        have hh : 0 ≤ N*p^2/m := by positivity
        linarith only [hh,show 24*(2*(N*p^2)/m)=48*(N*p^2/m) by ring,
          show 64*N*p^2/m = 64*(N*p^2/m) by ring]
  · rw [abs_div,abs_of_nonneg (sq_nonneg pp)]
    have hNum : |(6/m-9/m^2)*C-d| ≤ (C/m)*(9/m+24*δ+6/D) := by
      have hf : (6/m-9/m^2)*C-d = -(d-6*C/m) + -(9*C/m^2) := by ring
      rw [hf]
      calc
        _ ≤ |-(d-6*C/m)|+|-(9*C/m^2)| := abs_add_le _ _
        _ ≤ (24*δ+6/D)*C/m+9*C/m^2 := by
          have h9 : 0 ≤ 9*C/m^2 := by positivity
          simp only [abs_neg,abs_of_nonneg h9]
          exact add_le_add_left h _
        _ = _ := by ring
    have hPP := pow_le_pow_left₀ (show 0 ≤ p/2 by positivity) hpp 2
    calc
      _ ≤ (C/m)*(9/m+24*δ+6/D)/pp^2 := div_le_div_of_nonneg_right hNum (sq_nonneg _)
      _ ≤ ((2*D/m)*(9/m+24*δ+6/D))/((p/2)^2) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hDc) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hPP)
      _ = _ := by rw [hD]; field_simp [hm.ne',hp.ne',hN.ne']; ring

end
end JSP960.BookJointSurvival.Timeline
