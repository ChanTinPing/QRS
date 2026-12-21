module

public import CriticalQueryTrueResidualForestActualOriginalAnchorBudget
public import CriticalQueryTrueResidualForestActualOriginalOmissionSup
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable JSP960.BookJointSurvival.Timeline
open scoped Topology Classical
noncomputable section
universe u

/-- A single bad-source gate suffices for all deletions of a small
retained subset. No conditional union over the stopped transcript. -/
theorem native_original_all_omissions_degree_rows_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type u) [DecidableEq X], ∀ (G : SimpleGraph X) [DecidableRel G.Adj]
      (V : Finset X) (k D B K : ℕ) (M U σ : ℝ),
      let r := √(n:ℝ)
      V.card=n → (k:ℝ)≤2*r → (D:ℝ)≤2*r → (B:ℝ)≤r^(1/200:ℝ) →
      (K:ℝ)≤r^(21/50:ℝ) → 0≤M → M≤2*r → 0≤U → U≤r^(301/100:ℝ) →
      (∀ x∈V,(V.filter (G.Adj x)).card≤D) →
      (∀ x∈V,∀ y∈V,y≠x → (V.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B) →
      0≤σ → (∀ x∈V,|((V.filter (G.Adj x)).card:ℝ)-M|≤σ) →
      (∑ x∈V,(((V.filter (G.Adj x)).card:ℝ)-M)^2≤U) →
      sliceMean V k (fun S=>if ∃ J⊆S,J.card≤K ∧
        let H := residualClosedHole G V (S\J)
        let A := forestActualMeanDegree H G
        r/32≤A ∧
          r^2/8≤(H.card:ℝ) ∧
          ((r^(-93/100:ℝ)<∑ x∈H,1/(H.card:ℝ)*(((H.filter (G.Adj x)).card:ℝ)/A-1)^2) ∨
            ∃ x∈H, 64*(2*r^(53/100:ℝ)+9*σ)/r < |((H.filter (G.Adj x)).card:ℝ)/A-1|)
        then 1 else 0)≤(n:ℝ)*2*Real.exp (-r^(1/20:ℝ)/32) := by
  have hAnt := native_original_anchor_row_budget_small
  have hScale : ∀ᶠ n : ℕ in atTop,
      2113536*(√(n:ℝ))^(-99/100:ℝ)+16384*(√(n:ℝ))^(-47/50:ℝ)
        ≤(√(n:ℝ))^(-93/100:ℝ) := by
    have h1 := eventual_const_rpow_absorption (c:=4227072) (a:=(-99/100:ℝ)/2)
      (b:=(-93/100:ℝ)/2) (by norm_num)
    have h2 := eventual_const_rpow_absorption (c:=32768) (a:=(-47/50:ℝ)/2)
      (b:=(-93/100:ℝ)/2) (by norm_num)
    filter_upwards [h1,h2] with n h1 h2
    simp only [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg n)]
    have he (x:ℝ) : (1/2:ℝ)*x=x/2 := by ring
    simp only [he]
    linarith only [h1,h2]
  filter_upwards [hAnt,hScale,eventually_ge_atTop (400:ℕ)] with n hAnt hScale hn
  intro X _ G _ V k D B K M U σ
  dsimp only
  intro hV hk hD hB hK hM hM' hU hU' hDeg hCode hσ hSup hEner
  let r := √(n:ℝ)
  let N₀ := ((V.card-(D+1):ℕ):ℝ)
  let θ := r^(53/100:ℝ)/(4*r*((B:ℝ)+1)^2)
  let tr := r^(53/100:ℝ)
  let e := tr+(K:ℝ)*((B:ℝ)+1)+(D:ℝ)*forestAnchorMomentBias V.card N₀ k D B K M
  let c := Real.exp (-((k:ℝ)/(V.card:ℝ))*M)
  have hr20 : 20≤r := by
    have hh := Real.sqrt_le_sqrt (show (400:ℝ)≤n by exact_mod_cast hn)
    simpa [r,show √(400:ℝ)=20 by rw [show (400:ℝ)=20^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤20)]] using hh
  have hr : 1≤r := by linarith only [hr20]
  have hr0 : 0<r := zero_lt_one.trans_le hr
  have hr2 : r^2=n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hRoomP : ((k+D+1+2*D:ℕ):ℝ)<n := by
    push_cast
    change (k:ℝ)≤2*r at hk
    change (D:ℝ)≤2*r at hD
    rw [←hr2]
    nlinarith only [hk,hD,mul_le_mul_of_nonneg_right hr20 hr0.le,hr20]
  have hRoomP' : k+D+1+2*D<n := by exact_mod_cast hRoomP
  have hRoom : k<V.card-(D+1) := by omega
  have hSmall : 2*D≤V.card-(D+1)-k := by omega
  have hNcast : N₀=(n:ℝ)-((D:ℝ)+1) := by
    unfold N₀
    rw [hV,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have he := hAnt k D B K M hk hD hB hK hM hM'
  dsimp only at he
  have hBound : 0≤e ∧ e≤2*tr ∧ (k:ℝ)/N₀≤4/r := by
    unfold e tr
    rw [hV,hNcast]
    exact he
  have hN0 : 0<N₀ := Nat.cast_pos.mpr ((Nat.zero_le k).trans_lt hRoom)
  have hBB : ((B:ℝ)+1)^2≤4*r^(1/100:ℝ) := by
    have hOne : 1≤r^(1/200:ℝ) := Real.one_le_rpow hr (by norm_num)
    have h := pow_le_pow_left₀ (by positivity : 0≤(B:ℝ)+1)
      (show (B:ℝ)+1≤2*r^(1/200:ℝ) by linarith only [hB,hOne]) 2
    rw [mul_pow,←Real.rpow_mul_natCast hr0.le] at h
    convert h using 2 <;> norm_num
  obtain ⟨hθ,hθB,hExp⟩ := forest_original_anchor_row_exponent r k B hr hk
    (Nat.cast_nonneg _) hBB
  change 0≤θ at hθ
  change θ*((B:ℝ)+1)≤1 at hθB
  change (k:ℝ)*(θ*((B:ℝ)+1))^2-θ*tr≤-r^(1/20:ℝ)/32 at hExp
  refine (sliceMean_mono V k _ _ ?_).trans ((forest_omission_anchor_rows_tail G V k D B K
    hRoom hSmall hDeg hCode M θ tr hM hθ hθB).trans ?_)
  · intro S
    split_ifs with hBad hRows
    · exact le_rfl
    · exfalso
      obtain ⟨J,hJS,hJK,hA,Hsize,hLarge⟩ := hBad
      let H := residualClosedHole G V (S\J)
      let A := forestActualMeanDegree H G
      have hH0 : 0<(H.card:ℝ) := (by positivity : 0<r^2/8).trans_le Hsize
      have hMean := forest_hole_meanDegree_card G H hH0
      have hQ0 : 0≤(k:ℝ)/N₀ := div_nonneg (Nat.cast_nonneg _) hN0.le
      obtain hRMS := forest_original_omission_degree_rms G V S D K M c e
        ((k:ℝ)/N₀) U hDeg hEner hRows J hJS hJK H rfl A
        ((by positivity : 0<r/32).trans_le hA) hH0 hMean
      have hc : c≤1 := by
        unfold c
        rw [neg_mul]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg V.card)) hM))
      have h := forest_original_anchor_RMS_scale r A H.card c e _ D ((k:ℝ)/N₀) U hr hA
        Hsize (Real.exp_pos _).le hc hBound.1 hBound.2.1 (Nat.cast_nonneg D) hD
        hQ0 hBound.2.2 hU hU' hRMS
      rcases hLarge with hLarge|⟨x,hx,hLarge⟩
      · exact (not_lt_of_ge (h.trans hScale)) hLarge
      · have hc0 : 0≤c := (Real.exp_pos _).le
        have hActual := forest_original_omission_degree_sup G V S J hJS K D hJK
          M c e ((k:ℝ)/N₀) σ hc0 hQ0 hσ hDeg hSup hRows H rfl hH0
          ((by positivity : 0<r/32).trans_le hA) x hx
        have hrQ : ((k:ℝ)/N₀)*(D:ℝ)≤8 :=
          (mul_le_mul hBound.2.2 hD (Nat.cast_nonneg D) (by positivity)).trans_eq
            (by field_simp; ring)
        have hNum := mul_le_mul_of_nonneg_right hrQ hσ
        have hcσ := mul_le_mul_of_nonneg_right hc hσ
        have hs : 2*(e+((k:ℝ)/N₀)*(D:ℝ)*σ+c*σ)≤2*(2*tr+9*σ) := by
          have hE : e≤2*tr := hBound.2.1
          exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hE hNum) hcσ)
            (show (0:ℝ)≤2 by norm_num)).trans_eq (by ring)
        have hQ : 2*(e+((k:ℝ)/N₀)*(D:ℝ)*σ+c*σ)/A≤64*(2*tr+9*σ)/r := by
          refine ((div_le_div_of_nonneg_right hs ((by positivity : 0<r/32).trans_le hA).le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hA)).trans_eq ?_
          field_simp; ring
        exact (not_lt_of_ge (hActual.trans hQ)) hLarge
    · norm_num
    · exact le_rfl
  · dsimp only
    rw [hV]
    calc
      _ ≤ (n:ℝ)*(2*Real.exp (-r^(1/20:ℝ)/32)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hExp) (by norm_num)) (Nat.cast_nonneg n)
      _ = _ := by ring

#print axioms native_original_all_omissions_degree_rows_uniform
end
end JSP960.CriticalQuery.FixedSample



