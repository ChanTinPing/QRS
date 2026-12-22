module

public import CriticalQueryTrueResidualForestActualChordTotalRate
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

theorem forest_one_add_power_linear (x : ℝ) (hx : 0≤x) (hx1 : x≤1) (n : ℕ) :
    (1+x)^n-1≤((2:ℝ)^n-1)*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0≤1+x by positivity)
    have h1 := mul_le_mul_of_nonneg_left hx1 (show 0≤x*((2:ℝ)^n-1) by
      exact mul_nonneg hx (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))
    rw [pow_succ,pow_succ]
    nlinarith only [h,h1]

theorem forest_chord_A_linear (ε δ : ℝ) (hε : 0≤ε) (hε1 : ε≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (j : ℕ) :
    (1+ε)^(4*j)*(1+(j:ℝ)*δ+Real.exp ((j:ℝ)*δ)*((j:ℝ)*δ)^2)-1 ≤
      ((2:ℝ)^(4*j))*ε+
      ((2:ℝ)^(4*j))*((j:ℝ)+Real.exp (j:ℝ)*(j:ℝ)^2)*δ := by
  let F := (1+ε)^(4*j)
  have hF : F≤(2:ℝ)^(4*j) :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hε1]) _
  let E := (j:ℝ)*δ
  have hE0 : 0≤E := by unfold E; positivity
  have hE1 : E≤j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ1 (Nat.cast_nonneg _)
  have hδSq : δ^2≤δ := by
    nlinarith only [mul_le_mul_of_nonneg_right hδ1 hδ]
  have hESq : E^2≤(j:ℝ)^2*δ := by
    unfold E
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hδSq (sq_nonneg _)
  have hL := forest_one_add_power_linear ε hε hε1 (4*j)
  have hBound : E+Real.exp E*E^2≤((j:ℝ)+Real.exp (j:ℝ)*(j:ℝ)^2)*δ := by
    have h := mul_le_mul (Real.exp_le_exp.mpr hE1) hESq (sq_nonneg _) (Real.exp_nonneg _)
    unfold E at *
    linarith only [h]
  have hT := mul_le_mul hF hBound (by positivity : 0≤E+Real.exp E*E^2) (by positivity)
  change F*(1+E+Real.exp E*E^2)-1≤_
  calc
    _ = (F-1)+F*(E+Real.exp E*E^2) := by ring
    _ ≤ _ := by
      have hL' := hL.trans (by nlinarith only [hε] : ((2:ℝ)^(4*j)-1)*ε≤(2:ℝ)^(4*j)*ε)
      exact add_le_add hL' (hT.trans_eq (by ring))

set_option maxHeartbeats 3700000 in
theorem forest_chord_total_site_small_of_power_inputs
    (L m : ℕ) :
    ∃ C > (0:ℝ), ∃ W : ℕ, ∀ (N k p u ε δ d R₀ : ℝ) (b : ℕ),
      0<N → 0<d → 0≤k → 0≤p → 0≤u → 0≤ε → ε≤1 → 0≤δ → δ≤1 → 0≤R₀ →
      1/d≤R₀ → k/N≤R₀ → k*p*ε≤R₀ → k*p*δ≤R₀ → p≤R₀ → u≤R₀ →
      k*p*(k^2*p)^m≤R₀ →
      forestChordTotalSiteRate N k p u ε δ d b L m≤C*(b+3:ℕ)^W*R₀ := by
  classical
  let M := m+1
  let W := 2*M*(1+16*M*L)+L+2
  let c (j : ℕ) := (2:ℝ)^(4*j)+(2:ℝ)^(4*j)*((j:ℝ)+Real.exp (j:ℝ)*(j:ℝ)^2)+
      4*(j:ℝ)*(2:ℝ)^(4*j)*(2:ℝ)^(j-1)+
      ((2*j:ℕ):ℝ)^2*(1+(2:ℝ)^(8*j))+((2*j:ℕ):ℝ)^(2*j)*(2:ℝ)^(8*j)
  let C := 2*(9+∑ j∈range (m+2),(1+c j))
  refine ⟨C,by unfold C c; positivity, W,?_⟩
  intro N k p u ε δ d R₀ b hN hd hk hp hu hε hε1 hδ hδ1 hR hD hK hPε hPδ hP hU hTail
  let w := ((b+3:ℕ):ℝ)
  have hw : 1≤w := by unfold w; exact_mod_cast (show 1≤b+3 by omega)
  have hw0 : 0≤w := zero_le_one.trans hw
  have hwW : 1≤w^W := one_le_pow₀ hw
  have hDup : R₀≤w^W*R₀ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hwW hR
  have hB0 : 0≤((b+2:ℕ):ℝ) := Nat.cast_nonneg _
  have hBw : ((b+2:ℕ):ℝ)≤w := by unfold w; exact_mod_cast (by omega : b+2≤b+3)
  have hh (j : ℕ) (hj : j∈range (m+2)) :
      forestChordRatePerVertex N k p u ε δ b L j≤(1+c j)*(w^W*R₀) := by
    by_cases hj0 : j=0
    · subst j
      rw [forestChordRatePerVertex,ite_eq_left rfl]
      exact (hU.trans hDup).trans (by
        have hcj : 0≤c 0 := by unfold c; positivity
        nlinarith only [mul_nonneg hcj (show 0≤w^W*R₀ by positivity)])
    · rw [forestChordRatePerVertex,ite_eq_right hj0]
      dsimp only
      let B := ((b+2:ℕ):ℝ)^(1+16*j*L)
      let F := (1+ε)^(4*j)
      let ρ := (1+ε)^(8*j)
      let A := F*(1+(j:ℝ)*δ+Real.exp ((j:ℝ)*δ)*((j:ℝ)*δ)^2)-1
      let D₀ := ((2*j*(b+2):ℕ):ℝ)*F*(2/N)*(1+δ)^(j-1)
      have hJ : j≤M := by unfold M; exact Nat.le_of_lt_succ (mem_range.mp hj)
      have hE2 : (1+16*j*L)*(2*j)≤W := by
        have h : (1+16*j*L)*(2*j)≤(1+16*M*L)*(2*M) := by gcongr
        rw [Nat.mul_comm (1+16*M*L)] at h
        unfold W
        omega
      have hE1 : 1+16*j*L≤W := by
        calc
          _ = (1+16*j*L)*1 := by simp
          _ ≤ (1+16*j*L)*(2*j) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := hE2
      have hBw' : B≤w^W := (pow_le_pow_left₀ hB0 hBw _).trans (pow_le_pow_right₀ hw hE1)
      have hBww : B^(2*j)≤w^W := by
        calc
          _ ≤ (w^(1+16*j*L))^(2*j) := pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ hB0 hBw _) _
          _ = w^((1+16*j*L)*(2*j)) := (pow_mul _ _ _).symm
          _ ≤ _ := pow_le_pow_right₀ hw hE2
      have hFw : F≤(2:ℝ)^(4*j) := pow_le_pow_left₀ (by positivity) (by linarith only [hε1]) _
      have hρw : ρ≤(2:ℝ)^(8*j) := pow_le_pow_left₀ (by positivity) (by linarith only [hε1]) _
      have hδp : (1+δ)^(j-1)≤(2:ℝ)^(j-1) :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hδ1]) _
      have hA := forest_chord_A_linear ε δ hε hε1 hδ hδ1 j
      change A≤_ at hA
      have hA' : k*p*A≤((2:ℝ)^(4*j)+(2:ℝ)^(4*j)*((j:ℝ)+Real.exp (j:ℝ)*(j:ℝ)^2))*R₀ := by
        have he := mul_le_mul_of_nonneg_left hA (show 0≤k*p by positivity)
        have h1 := mul_le_mul_of_nonneg_left hPε (show 0≤(2:ℝ)^(4*j) by positivity)
        have h2 := mul_le_mul_of_nonneg_left hPδ (show 0≤(2:ℝ)^(4*j)*((j:ℝ)+Real.exp (j:ℝ)*(j:ℝ)^2) by positivity)
        nlinarith only [he,h1,h2]
      have hD₀ : k*D₀≤4*(j:ℝ)*w*(2:ℝ)^(4*j)*(2:ℝ)^(j-1)*R₀ := by
        have hEq : k*D₀=4*(j:ℝ)*((b+2:ℕ):ℝ)*F*(1+δ)^(j-1)*(k/N) := by
          unfold D₀
          push_cast
          ring
        rw [hEq]
        have h1 := mul_le_mul hBw hFw (show 0≤F by unfold F; positivity) hw0
        have h2 := mul_le_mul h1 hδp (show 0≤(1+δ)^(j-1) by positivity) (by positivity)
        have h3 := mul_le_mul h2 hK (show 0≤k/N by positivity) (by positivity)
        rw [show 4*(j:ℝ)*((b+2:ℕ):ℝ)*F*(1+δ)^(j-1)*(k/N) =
          4*(j:ℝ)*(((b+2:ℕ):ℝ)*F*(1+δ)^(j-1)*(k/N)) by ring]
        exact (mul_le_mul_of_nonneg_left h3 (show 0≤4*(j:ℝ) by positivity)).trans_eq (show 4*(j:ℝ)*(w*(2:ℝ)^(4*j)*(2:ℝ)^(j-1)*R₀)=4*(j:ℝ)*w*(2:ℝ)^(4*j)*(2:ℝ)^(j-1)*R₀ by ring)
      have hWW : w≤w^W := by
        simpa only [pow_one] using pow_le_pow_right₀ hw (show 1≤W by unfold W; omega)
      have hD₁ := hD₀.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWW
          (show 0≤4*(j:ℝ) by positivity)) (show 0≤(2:ℝ)^(4*j) by positivity))
          (show 0≤(2:ℝ)^(j-1) by positivity)) hR)
      have hP₁ : p+ρ*u≤(1+(2:ℝ)^(8*j))*R₀ := by
        have hh := mul_le_mul hρw hU hu (by positivity : 0≤(2:ℝ)^(8*j))
        linarith only [hP,hh]
      have hB₁ := mul_le_mul_of_nonneg_left
        (mul_le_mul hBw' hP₁ (show 0≤p+ρ*u by unfold ρ; positivity) (by positivity))
        (sq_nonneg ((2*j:ℕ):ℝ))
      have hB₂ := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hρw hBww (show 0≤B^(2*j) by unfold B; positivity) (by positivity)) hU hu (by positivity))
        (show 0≤((2*j:ℕ):ℝ)^(2*j) by positivity)
      simp only [Nat.cast_pow]
      change k*p*A+k*D₀+((2*j:ℕ):ℝ)^2*B*(p+ρ*u)+
        ((2*j:ℕ):ℝ)^(2*j)*ρ*B^(2*j)*u≤_
      unfold c
      have hA'' := hA'.trans (mul_le_mul_of_nonneg_left hDup (by positivity :
        0≤(2:ℝ)^(4*j)+(2:ℝ)^(4*j)*((j:ℝ)+Real.exp (j:ℝ)*(j:ℝ)^2)))
      have hh' := add_le_add (add_le_add hA'' hD₁) (add_le_add hB₁ hB₂)
      linarith only [show 0≤w^W*R₀ by positivity, hh']
  have hs := sum_le_sum hh
  rw [←sum_mul] at hs
  unfold forestChordTotalSiteRate
  have hW₀ : (((b+1+2:ℕ)^L:ℕ):ℝ)≤w^W := by
    rw [show b+1+2=b+3 by omega,Nat.cast_pow]
    change w^L≤w^W
    exact pow_le_pow_right₀ hw (by unfold W; omega)
  have hD' := mul_le_mul hW₀ (mul_le_mul_of_nonneg_left hD (show 0≤(5/3:ℝ) by norm_num))
    (by positivity : 0≤(5/3:ℝ)*(1/d)) (by positivity : 0≤w^W)
  have hK' := mul_le_mul_of_nonneg_left hK (show 0≤(4:ℝ) by norm_num)
  have hTail' := mul_le_mul_of_nonneg_left hTail (show 0≤(3:ℝ) by norm_num)
  have hK'' := hK'.trans (mul_le_mul_of_nonneg_left hDup (show 0≤(4:ℝ) by norm_num))
  have hTail'' := hTail'.trans (mul_le_mul_of_nonneg_left hDup (show 0≤(3:ℝ) by norm_num))
  change 2*(_+_+_+_)≤C*w^W*R₀
  unfold C
  rw [show 5/(3*d)=5/3*(1/d) by field_simp,
    show k*(4/N)=4*(k/N) by ring]
  nlinarith only [hD',hK'',hs,hTail'',show 0≤w^W*R₀ by positivity]

#print axioms forest_chord_total_site_small_of_power_inputs
end
end JSP960.CriticalQuery.Predictable
