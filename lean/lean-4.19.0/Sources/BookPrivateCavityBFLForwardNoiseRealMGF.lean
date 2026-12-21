module

public import BookPrivateCavityBFLForwardNoiseMoving
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

set_option maxHeartbeats 1850000 in
/-- Ready-to-use centred MGF for the actual pair of signed normalised
ladder counts, evaluated in one and the same accepted triangle step. -/
theorem bflNoise_real_signed_step_mgf (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hRootS : ∀ e∈s.edges,1<e.2) (hRootT : ∀ e∈t.edges,1<e.2)
    {N : ℕ} (a b : Fin N) (T : Finset Offer) (g : Graph) (hnd : g.Nodup)
    (hO : (ordinaryChoices T g ∅).Nonempty)
    (m D δ S S' U U' ζ A θ C : ℝ) (hm : 0<m) (hD : 0<D)
    (hδ : 0≤δ) (hδ1 : δ≤1/2) (hM : (g.toFinset.card:ℝ)=m)
    (hRows : ∀ e∈g,(1-δ)*D≤((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ)≤(1+δ)*D)
    (hS : 0<S) (hS' : S/2≤S') (hU : 0<U) (hU' : U/2≤U') (hζ : 0<ζ) (hA : 0<A)
    (hCS : 6*((s.last+1:ℕ):ℝ)≤C)
    (hCT : 6*((t.last+1:ℕ):ℝ)≤C)
    (hVS : 216*((s.last+1:ℕ):ℝ)*(s.edges.card:ℝ)≤C)
    (hVT : 216*((t.last+1:ℕ):ℝ)*(t.edges.card:ℝ)≤C)
    (hSmall : 2*|θ| *(C*A/ζ)≤1)
    (hWS : (bflRootedCopies s hs.1 N a b g:ℝ)≤2*S)
    (hWT : (bflRootedCopies t ht.1 N a b g:ℝ)≤2*U)
    (hPinS : ∀ (pin : Fin (s.last+1)) (tip : Fin N),1<pin.val →
      rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) g≤A*S)
    (hPinT : ∀ (pin : Fin (t.last+1)) (tip : Fin N),1<pin.val →
      rootedExtCount (bflNoisePinRoster t ht a b pin tip) (bflTestEdges t) g≤A*U) :
    let O := ordinaryChoices T g ∅;
    let X (u : Offer) := bflNoiseLoss s hs a b g u/(ζ*S');
    let Y (u : Offer) := bflNoiseLoss t ht a b g u/(ζ*U');
    let d₁ := (∑ u∈O,X u)/(O.card:ℝ);
    let d₂ := (∑ u∈O,Y u)/(O.card:ℝ);
    (∑ u∈O,Real.exp (θ*(-(X u-d₁)+(Y u-d₂))))/(O.card:ℝ) ≤
      Real.exp (4*θ^2*(C*A/(m*ζ^2))) := by
  let O := ordinaryChoices T g ∅
  let X (u : Offer) := bflNoiseLoss s hs a b g u/(ζ*S')
  let Y (u : Offer) := bflNoiseLoss t ht a b g u/(ζ*U')
  let J₁ := 6*((s.last+1:ℕ):ℝ)*A/ζ
  let J₂ := 6*((t.last+1:ℕ):ℝ)*A/ζ
  let V := C*A/(m*ζ^2)
  have hJ₁ : 0<J₁ := by unfold J₁; positivity
  have hJ₂ : 0<J₂ := by unfold J₂; positivity
  have HS := bflNoise_real_scaled_loss s hs hRootS a b T g hnd hO m D δ S S' ζ A hm hD hδ hδ1
    hM hRows hS hS' hζ hA hWS hPinS
  have HT := bflNoise_real_scaled_loss t ht hRootT a b T g hnd hO m D δ U U' ζ A hm hD hδ hδ1
    hM hRows hU hU' hζ hA hWT hPinT
  have Hsmall (J : ℝ) (hJ : 0≤J) (hJ' : J≤C*A/ζ) : |(2*θ)*J|≤1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hJ,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact (mul_le_mul_of_nonneg_left hJ' (by positivity)).trans hSmall
  have h1 := Hsmall J₁ hJ₁.le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCS hA.le) hζ.le)
  have h2 := Hsmall J₂ hJ₂.le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCT hA.le) hζ.le)
  have hB1 := HS.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hVS hA.le)
    (show 0≤m*ζ^2 by positivity))
  have hB2 := HT.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hVT hA.le)
    (show 0≤m*ζ^2 by positivity))
  exact bflNoise_signed_centered_mgf O hO X Y J₁ J₂ V θ hJ₁ hJ₂ HS.1 HT.1 h1 h2 hB1 hB2

/-- For the critical-strip condition, the deterministic rescaling of
both counts is paid in the drift, not in the stochastic noise bound. -/
theorem bflNoise_add_signed_drift {I : Type*} (O : Finset I)
    (X Y : I→ℝ) (B θ D : ℝ) (hθ : 0≤θ)
    (hMean : B-(∑ u∈O,X u)/(O.card:ℝ)+(∑ u∈O,Y u)/(O.card:ℝ)≤0)
    (hNoise : (∑ u∈O,Real.exp (θ*(-(X u-(∑ v∈O,X v)/(O.card:ℝ))+
        (Y u-(∑ v∈O,Y v)/(O.card:ℝ)))))/(O.card:ℝ)≤Real.exp D) :
    (∑ u∈O,Real.exp (θ*(B-X u+Y u)))/(O.card:ℝ)≤Real.exp D := by
  let d₁ := (∑ u∈O,X u)/(O.card:ℝ)
  let d₂ := (∑ u∈O,Y u)/(O.card:ℝ)
  let c := Real.exp (θ*(B-d₁+d₂))
  have hF : ∀ u : I, Real.exp (θ*(B-X u+Y u)) =
      c*Real.exp (θ*(-(X u-d₁)+(Y u-d₂))) := by
    intro u
    unfold c
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hF]
  rw [← Finset.mul_sum,mul_div_assoc]
  have hC : c≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hMean)
  exact (mul_le_mul_of_nonneg_left hNoise (Real.exp_nonneg _)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (Real.exp_nonneg D))

end JSP960.BookPrivateCavity

