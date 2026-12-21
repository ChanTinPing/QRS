module

public import Response.SATSign.FaceHighRelax
public import Response.SATSign.FaceHighConstraint
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (UnitInterval Law)
open Response.SAT

/-- Expose the posterior excess over the no-information moments; only
this correction appears as an unknown in the finite box. -/
noncomputable def warningExcess (P : Law) (Γ : ChannelLaw) (j t : ℕ) : ℝ :=
  (mixed Γ j t)^2-(lawMoment P (j+t))^2

theorem warningExcess_gap (P : Law) (Γ : ChannelLaw) (j t : ℕ) :
    warningExcess P Γ j t-warningExcess P Γ (j+1) t+
        ((lawMoment P (j+t))^2-(lawMoment P (j+1+t))^2) =
      highBlueMomentGap Γ j t := by
  unfold warningExcess highBlueMomentGap
  ring

noncomputable def warningShift (P : Law) (T : ℕ) (w : ℕ→ℕ→ℝ) (j : ℕ) : ℝ :=
  ∑ t∈range (T+1),w j t*((lawMoment P (j+t))^2-(lawMoment P (j+1+t))^2)

noncomputable def warningFiniteRow (P : Law) (Γ : ChannelLaw) (T : ℕ)
    (w : ℕ→ℕ→ℝ) (shift : ℕ→ℝ) (j : ℕ) : ℝ :=
  (∑ t∈range (T+1),w j t*(warningExcess P Γ j t-warningExcess P Γ (j+1) t))+shift j

theorem warningFiniteRow_decomp (P : Law) (Γ : ChannelLaw) (T : ℕ)
    (w : ℕ→ℕ→ℝ) (shift : ℕ→ℝ) (j : ℕ) :
    warningFiniteRow P Γ T w shift j+(warningShift P T w j-shift j)=
      ∑ t∈range (T+1),w j t*highBlueMomentGap Γ j t := by
  unfold warningFiniteRow warningShift
  rw [add_assoc,add_sub_cancel]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _=>by rw [← mul_add,warningExcess_gap]

/-- The actual process satisfies the rounded signed quadratic cut used by
the integer high-band boxes. Offset apertures, rounded weights and the
first-column price can be supplied as arbitrary valid enclosures. -/
theorem highBlue_stationary_roundedCut {prior : Law} {Γ : ChannelLaw} {d : ℝ}
    (hr : Regular prior) (hCal : Calibrated prior Γ) (hd : 0≤d)
    (hfix : scalar d prior=prior)
    {M : ℝ} (hM : (∫ u,like u*((report u.1.2 u.2.2).val)^2 ∂stars d Γ)=M)
    {HU μU l h p₀ : ℝ} (hm : 0<1-2*lawMoment prior 1)
    (hH : 1-2*lawMoment prior 1≤HU) (hμ : lawMoment prior 1≤μU)
    (hl : 0<l) (hI : M∈Icc l h)
    (hp₀ : 0≤p₀) (hpL : p₀≤highBluePoissonHit d Γ 1)
    (J T : ℕ) (u v : ℕ→ℝ) (w : ℕ→ℕ→ℝ) (shift ε : ℕ→ℝ)
    (hu : ∀ j,highBlueR d Γ j 0≤u j) (hv : ∀ j,highBlueTheta d Γ j≤v j)
    (hW₀ : ∀ j,w j 0≤d*(1-2*lawMoment prior 1)*highBluePsi (u j))
    (hW : ∀ j,∀ t∈range T,w j (t+1)≤d*Real.exp (-u j)*highBluePsi (v j)*
      highPriorCoefficient (armPrior d prior) (armPrior d prior) (t+1))
    (hwn : ∀ j t,0≤w j t)
    (hε : ∀ j,0≤ε j)
    (hShift : ∀ j,warningShift prior T w j-ε j≤shift j ∧ shift j≤warningShift prior T w j) :
    let B := warningFiniteRow prior Γ T w shift
    let m := (l+h)/2
    B 1+p₀*B 2/2+(∑ j∈range J,(B (j+2)^2-ε (j+2)^2)/HU)+
      m-μU+(M^2-m^2-(h-l)^2/4)/(2*m)≤0 := by
  let H := 1-2*lawMoment prior 1
  let p := highBluePoissonHit d Γ
  let q := fun j=>highBlueFiniteDelta d Γ (armPrior d prior) j T
  let L := fun j=>H*p j+q j
  let B := warningFiniteRow prior Γ T w shift
  have hL (j : ℕ) : 0≤L j :=
    add_nonneg (mul_nonneg hm.le (highBluePoissonHit_nonneg hd Γ j))
      (highBlueFiniteDelta_nonneg hd Γ _ j T)
  have hBl (j : ℕ) : -ε j≤B j := by
    have hNN : 0≤∑ t∈range (T+1),w j t*highBlueMomentGap Γ j t :=
      sum_nonneg fun t _=>mul_nonneg (hwn j t) (highBlueMomentGap_nonneg Γ j t)
    rw [← warningFiniteRow_decomp prior Γ T w shift j] at hNN
    have hSh := (hShift j).1
    change -ε j≤warningFiniteRow prior Γ T w shift j
    linarith only [hNN,hSh]
  have hBu (j : ℕ) : B j≤L j := by
    have H₁ := highBlue_lower_weights hd Γ (armPrior d prior) j T hm.le (hu j) (hv j) (w j) (hW₀ j) (hW j)
    have hS := sum_range_succ' (fun t=>w j t*highBlueMomentGap Γ j t) T
    rw [add_comm,← hS,← warningFiniteRow_decomp prior Γ T w shift j] at H₁
    have hSh := (hShift j).2
    change warningFiniteRow prior Γ T w shift j≤_
    exact le_trans (le_add_of_nonneg_right (sub_nonneg.2 hSh)) H₁
  have hb := highBlue_stationary_cut hr hCal hd hfix hM (by simpa only [lawMoment,pow_one] using hm) J T
  have hB : L 1+(p 1*L 2+p 2*q 1)/2+(∑ j∈range J,L (j+2)^2/H) ≤ lawMoment prior 1-M := by
    simpa [L,p,q,H,lawMoment] using hb
  have Hcut := highCommonWarning_cut ((range J).image (fun j=>j+2)) B L ε hm hH
    hp₀ hpL (mul_nonneg (highBluePoissonHit_nonneg hd Γ 2) (highBlueFiniteDelta_nonneg hd Γ (armPrior d prior) 1 T))
    hL hε hBl hBu hl hI hμ
  have hJ (f : ℕ→ℝ) : (∑ j ∈ (range J).image (fun j=>j+2),f j)=∑ j∈range J,f (j+2) := by
    rw [sum_image]
    exact fun a _ b _ e=>Nat.add_right_cancel e
  rw [hJ] at Hcut
  have hFin := Hcut hB
  dsimp only at hFin
  rwa [hJ] at hFin

end Response.SATSign
