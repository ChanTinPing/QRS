module

public import Response.SATSign.OrbitBuild
@[expose] public section

namespace Response.SATSign

private theorem meshScale_pos_int : (0:ℤ)<meshScale := by decide +kernel

private theorem meshScale_pos_real : (0:ℝ)<meshScale := by exact_mod_cast meshScale_pos_int

private theorem strip_ratio (j n h : ℕ) :
    (((8*(h:ℤ)-4*(n:ℤ))^2+(j*j:ℕ) : ℤ):ℝ) / ((64*(h+1)^2:ℕ):ℝ) =
    ‖((h:ℂ)-spectralZ n ((j:ℝ)/8))/(h+1 : ℕ)‖^2 := by
  rw [betaCoeff_ratio_sq]
  push_cast
  field_simp [show (h:ℝ)+1 ≠ 0 by positivity]
  ring

private theorem strip_factor_ge_one {n h j : ℕ}
    (hc : j*j+16*n*n≥64*((n+2)*h+1)) :
    1≤‖((h:ℂ)-spectralZ n ((j:ℝ)/8))/(h+1 : ℕ)‖^2 := by
  rw [betaCoeff_ratio_sq,le_div_iff₀ (by positivity)]
  have hh : (j:ℝ)^2+16*(n:ℝ)^2 ≥ 64*((n+2)*h+1) := by
    exact_mod_cast (show j^2+16*n^2 ≥ 64*((n+2)*h+1) by simpa only [pow_two,mul_assoc] using hc)
  push_cast
  nlinarith

/-- The stopping point is where the successive squared coefficient ratio
falls below one. All earlier indices remain below the carried bound. -/
theorem stripSquare_sound (j n fuel h : ℕ) (p : ℤ) (hh : 1≤h) (hp : 0≤p)
    (hEnd : j*j+16*n*n≤64*((n+2)*(h+fuel)+1))
    (hOld : ∀ k, 1≤k → k≤h →
      ‖betaCoeff (spectralZ n ((j:ℝ)/8)) k‖^2 ≤ (p:ℝ)/(meshScale:ℝ)) :
    ∀ k, 1≤k → ‖betaCoeff (spectralZ n ((j:ℝ)/8)) k‖^2 ≤
      (stripSquare j n fuel h p:ℝ)/(meshScale:ℝ) := by
  induction fuel generalizing h p with
  | zero =>
    intro k hk
    by_cases hkh : k≤h
    · exact hOld k hk hkh
    · refine (betaCoeff_tail_nonincreasing n h j ?_ _ (le_of_lt (lt_of_not_ge hkh))).trans
        (hOld h hh le_rfl)
      simpa [pow_two,mul_assoc] using hEnd
  | succ fuel ih =>
    simp only [stripSquare]
    split_ifs with ha
    · let r : ℤ := 8*(h:ℤ)-4*(n:ℤ)
      let d : ℤ := (64*(h+1)^2:ℕ)
      let N : ℤ := r*r+(j*j:ℕ)
      let p' := ceilDiv (p*N) d
      have hd : 0 < d := by dsimp [d]; positivity
      have hd' : (0:ℝ)<d := by exact_mod_cast hd
      have hR : (N:ℝ)/(d:ℝ) = ‖((h:ℂ)-spectralZ n ((j:ℝ)/8))/(h+1 : ℕ)‖^2 := by
        unfold N d r
        simpa [pow_two] using strip_ratio j n h
      have hN : 1≤(N:ℝ)/(d:ℝ) := hR.symm ▸ strip_factor_ge_one ha
      have hceil : ((p:ℝ)/(meshScale:ℝ))*((N:ℝ)/(d:ℝ)) ≤ (p':ℝ)/(meshScale:ℝ) := by
        have t := div_le_ceil (p*N) hd
        push_cast at t
        have t' := div_le_div_of_nonneg_right t meshScale_pos_real.le
        convert t' using 1
        ring
      have hp0 : 0≤(p:ℝ)/(meshScale:ℝ) := div_nonneg (Int.cast_nonneg hp) meshScale_pos_real.le
      have hkeep : (p:ℝ)/(meshScale:ℝ) ≤ (p':ℝ)/(meshScale:ℝ) :=
        le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hN hp0) hceil
      have hp' : 0≤p' := by
        have h0 := hp0.trans hkeep
        exact_mod_cast (show (0:ℝ) ≤ (p':ℝ) from by
          simpa only [zero_mul] using (le_div_iff₀ meshScale_pos_real).mp h0)
      apply ih (h+1) p' (by omega) hp' (by simpa only [show h+1+fuel=h+(fuel+1) by omega] using hEnd)
      intro k hk hle
      by_cases hf : k≤h
      · exact (hOld k hk hf).trans hkeep
      · have hkh : k=h+1 := by omega
        subst k
        rw [betaCoeff,Complex.norm_mul,mul_pow,← hR,mul_comm]
        exact (mul_le_mul_of_nonneg_right (hOld h hh le_rfl) (hN.trans' zero_le_one)).trans hceil
    · intro k hk
      by_cases hb : k≤h
      · exact hOld k hk hb
      · apply (betaCoeff_tail_nonincreasing n h j (by
          simp only [pow_two,mul_assoc] at *
          omega) _ (lt_of_not_ge hb).le).trans
        exact hOld h hh le_rfl

theorem strip_init_sound (j n : ℕ) :
    ‖betaCoeff (spectralZ n ((j:ℝ)/8)) 1‖^2 ≤
      (ceilDiv (((j*j+16*n*n:ℕ):ℤ)*meshScale) 64:ℝ)/(meshScale:ℝ) := by
  rw [betaCoeff_first,norm_neg,pow_two,Complex.norm_mul_self_eq_normSq]
  unfold spectralZ Complex.normSq
  simp
  have ha := div_le_ceil (((j*j+16*n*n:ℕ):ℤ)*meshScale) (show (0:ℤ)<64 by decide)
  push_cast at ha
  refine (le_div_iff₀ meshScale_pos_real).mpr ?_
  convert ha using 1
  ring

theorem stripSquare_global {j n : ℕ} (hj : j≤512) (hn : n≤32) (h : ℕ) (hh : 1≤h) :
    ‖betaCoeff (spectralZ n ((j:ℝ)/8)) h‖^2 ≤
      (stripSquare j n 2200 1 (ceilDiv (((j*j+16*n*n:ℕ):ℤ)*meshScale) 64):ℝ)/(meshScale:ℝ) := by
  let p := ceilDiv (((j*j+16*n*n:ℕ):ℤ)*meshScale) 64
  have hp : 0≤p := by
    have h0 := (sq_nonneg _).trans (strip_init_sound j n)
    have hh' : (0:ℝ) ≤ (p:ℝ) := by
      simpa only [zero_mul] using (le_div_iff₀ meshScale_pos_real).mp h0
    exact_mod_cast hh'
  apply stripSquare_sound j n 2200 1 p (by omega) hp _ _ h hh
  · have a : j*j ≤ 512*512 := Nat.mul_le_mul hj hj
    have b : 16*n*n ≤ 16*32*32 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hn
    have c : 64*(2*2201+1)≤64*((n+2)*(1+2200)+1) := by omega
    omega
  · intro k hk hK
    have : k=1 := by omega
    rw [this]
    exact strip_init_sound j n

theorem absCeilSqrt_le_sq {z : ℤ} (hz : 0≤z) :
    (z:ℝ) ≤ (absCeilSqrt z:ℝ)^2 := by
  have hi : z ≤ (absCeilSqrt z)^2 := by
    unfold absCeilSqrt
    have hi' : ((z.toNat:ℕ):ℤ) ≤ ((ceilSqrt z.toNat:ℕ):ℤ)^2 := by
      exact_mod_cast (ceilSqrt_sound z.toNat)
    rwa [Int.toNat_of_nonneg hz] at hi'
  exact_mod_cast hi

theorem stripNodeBudget_sound {j n h : ℕ} (hj : j≤512) (hn : n≤32)
    (hjn : 0<j ∨ 0<n) (hh : 1≤h) :
    normalizedWeight j n * ‖betaCoeff (spectralZ n ((j:ℝ)/8)) h‖ ≤
      (stripNodeBudget j n:ℝ)/(meshScale:ℝ)^2 := by
  let a := betaCoeff (spectralZ n ((j:ℝ)/8)) h
  let p := stripSquare j n 2200 1 (ceilDiv (((j*j+16*n*n:ℕ):ℤ)*meshScale) 64)
  let g := normalizedWeight j n
  let G := (normalizedWeightBox j n).hi
  let q := absCeilSqrt (p*meshScale)
  have hg : 0≤g := by unfold g normalizedWeight gammaWeight; positivity
  have hG : g≤(G:ℝ)/(meshScale:ℝ) := by
    apply (le_div_iff₀ meshScale_pos_real).mpr
    simpa only [mul_comm] using (normalizedWeightBox_sound j n hjn).2
  have hB : ‖a‖^2≤(p:ℝ)/(meshScale:ℝ) := stripSquare_global hj hn h hh
  have hp : (0:ℝ)≤p := by
    have h0 := (sq_nonneg _).trans hB
    simpa only [zero_mul] using (le_div_iff₀ meshScale_pos_real).mp h0
  have hq : 0≤(q:ℝ) := by
    unfold q absCeilSqrt
    exact_mod_cast (show 0≤(ceilSqrt (p*meshScale).toNat:ℕ) by omega)
  have hb : 0≤(q:ℝ)/(meshScale:ℝ) := div_nonneg hq meshScale_pos_real.le
  have hqS := absCeilSqrt_le_sq (z := p*meshScale)
    (Int.mul_nonneg (by exact_mod_cast hp) meshScale_pos_int.le)
  push_cast at hqS
  have hqC : (p:ℝ)/(meshScale:ℝ) ≤ ((q:ℝ)/(meshScale:ℝ))^2 := by
    rw [div_pow]
    refine (le_div_iff₀ (sq_pos_of_pos meshScale_pos_real)).mpr ?_
    convert hqS using 1
    field_simp [meshScale_pos_real.ne']
  have hnrm : ‖a‖≤(q:ℝ)/(meshScale:ℝ) :=
    (sq_le_sq₀ (norm_nonneg _) hb).mp (hB.trans hqC)
  change g*‖a‖≤((G*q:ℤ):ℝ)/(meshScale:ℝ)^2
  push_cast
  calc
    _ ≤ ((G:ℝ)/(meshScale:ℝ))*((q:ℝ)/(meshScale:ℝ)) :=
      mul_le_mul hG hnrm (norm_nonneg _) (hg.trans hG)
    _ = _ := by ring

theorem stripNodes_limits {j n : ℕ} (h : (j,n) ∈ stripNodes) :
    129≤j ∧ j≤512 ∧ n≤32 := by
  simp only [stripNodes,List.mem_flatMap,List.mem_map,List.mem_range',List.mem_range,Prod.mk.injEq] at h
  obtain ⟨a,⟨i,hi,ha⟩,b,hb,hab,hbn⟩ := h
  omega

set_option exponentiation.threshold 2048 in
/-- All middle-frequency terms may be discarded together. The replacement
is deterministic, depends only on the grid, and is valid for a different
multiplier at every node, provided all lie in [0,1]. -/
theorem stripBudget_sound (h : ℕ) (hh : 1≤h) (v : ℕ → ℕ → ℝ)
    (hv : ∀ j n, 0≤v j n ∧ v j n≤1) :
    |(stripNodes.map fun (j,n) =>
      normalizedWeight j n * (betaCoeff (spectralZ n ((j:ℝ)/8)) h).re * v j n).sum| ≤
      (stripBudget:ℝ)/(orbitScale:ℝ) := by
  have hd : (0:ℤ) < 2^(2*orbitC-orbitB) := by positivity
  have hF : (0:ℝ) < orbitScale := by exact_mod_cast (show (0:ℤ)<orbitScale by decide)
  have hm (j n : ℕ) (hs : (j,n) ∈ stripNodes) :
      |normalizedWeight j n * (betaCoeff (spectralZ n ((j:ℝ)/8)) h).re * v j n| ≤
      (stripNodeBudget j n:ℝ)/(meshScale:ℝ)^2 := by
    obtain ⟨hl,hj,hn⟩ := stripNodes_limits hs
    have h1 := stripNodeBudget_sound hj hn (Or.inl (by omega)) hh
    have hn0 : 0≤normalizedWeight j n := by unfold normalizedWeight gammaWeight; positivity
    rw [abs_mul,abs_mul,abs_of_nonneg hn0,abs_of_nonneg (hv j n).1]
    refine le_trans (mul_le_of_le_one_right (mul_nonneg hn0 (abs_nonneg _)) (hv j n).2) ?_
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hn0).trans h1
  have hList (xs : List (ℕ × ℕ)) (hs : ∀ q ∈ xs, q∈stripNodes) :
      |(xs.map fun (j,n) => normalizedWeight j n *
        (betaCoeff (spectralZ n ((j:ℝ)/8)) h).re * v j n).sum| ≤
      ((xs.map fun (j,n) => stripNodeBudget j n).sum:ℤ)/(meshScale:ℝ)^2 := by
    induction xs with
    | nil => simp
    | cons q xs ih =>
      obtain ⟨j,n⟩ := q
      simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
      exact (abs_add_le _ _).trans (add_le_add (hm j n (hs _ (by simp)))
        (ih fun q hq => hs q (by simp [hq])))
  refine (hList stripNodes (fun _ hq => hq)).trans ?_
  change (stripRaw:ℝ)/(meshScale:ℝ)^2 ≤ (stripBudget:ℝ)/(orbitScale:ℝ)
  have hceil := div_le_ceil stripRaw hd
  unfold stripBudget intCeilBits
  have hScale : (meshScale:ℝ)^2 = ((2^(2*orbitC-orbitB):ℤ):ℝ)*(orbitScale:ℝ) := by
    norm_num [meshScale,orbitScale,orbitC,orbitB]
  rw [hScale, ← div_div]
  exact div_le_div_of_nonneg_right hceil hF.le

end Response.SATSign
