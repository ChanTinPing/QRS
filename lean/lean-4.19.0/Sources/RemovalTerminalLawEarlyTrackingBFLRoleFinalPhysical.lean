module

public import RemovalTerminalLawEarlyTrackingBFLRoleFinalFinite
public import RemovalTerminalLawEarlyTrackingBFLRoleAsymKnobs
public import RemovalTerminalLawEarlyTrackingBFLRoleCalibrationBudget
public import BookPrivateCavityBFLActualAuxAll
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival BookJointSurvival.Timeline Filter
open scoped BigOperators Topology

set_option maxHeartbeats 7800000 in
theorem bflRole_physical_drift_from_cutoff_guards
    {N M : ℕ} (hM : 3≤M) (hN : 32≤N)
    (hMcut : 1/(M:ℝ)≤1/10000000000) {γ qa ηO ηD ηS ε : ℝ} (ha : 0<qa)
    (hnumeric : BFLRoleAsymKnobs N M γ qa ηO ηD ηS)
    (z : TrackingState) (hBefore : sharedBFLBeforeStrips N M γ z.index z.graph)
    (hAux : ¬sharedBFLAllAuxBad N M γ qa ηO ηD ηS ε z)
    (a b : Fin N) (hab : a≠b)
    (u : List LadderLetter) (c : LadderLetter) (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hrun : ladderRun emptyLadder u=some s) (hc : ladderStep s c=some t)
    (hW : BFLBoundedWord M (u++[c])) (sign : ℝ) (hsign : |sign|=1) :
    let T := physicalCompleteOffers N
    let m₀ := (N.choose 2:ℝ)
    let ω := bflSignedWeight M (u++[c]).length (escapeCount (u++[c]))
    (1-1/(4*(t.edges.card:ℝ)))*ω≤sign*bflNoiseScore t s ht hs a b M γ m₀ z →
    sign*bflNoiseScore t s ht hs a b M γ m₀ z≤ω →
    (ordinaryChoices T z.graph ∅).Nonempty →
    (∑ j∈ordinaryChoices T z.graph ∅,
       (sign*bflNoiseScore t s ht hs a b M γ m₀ (trackingNext T ∅ z j)-
         sign*bflNoiseScore t s ht hs a b M γ m₀ z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0 := by
  dsimp only
  intro hLo hUp hNon
  let T := physicalCompleteOffers N
  let x : ℝ := N
  let p := sharedBFLp N z.index
  let ζ := sharedBFLζ N M γ z.index
  let D := sharedBFLD N z.index
  let m₀ := (N.choose 2:ℝ)
  let m := bflStripMass m₀ z.index
  let C₀ := bflSignedWeight M 1 0
  let C := bflRoleRowC M
  let L : ℝ := ((6*M+2:ℕ):ℝ)
  let α := x^(-qa)
  let E := bflRoleHostEps N M γ ηD
  let η := 2*E
  let Q := ((liveProposals T z.graph).card:ℝ)
  let rate := 3/m
  let κ := rate*Q
  let r := C*(κ*ζ)
  have hi : z.index≤sharedBFLH N := hBefore.1
  have hscl := sharedBFL_physical_scalar_at (by omega : 16≤N) hi hMcut γ
  have hp : 0<p := hscl.pPos
  have hζ : 0<ζ := hscl.ζPos
  have hζU : ζ≤x^(-γ) := hscl.ζUpper
  have hm : 3<m := hscl.massThree
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤N by omega)
  have hx : 0<x := by linarith only [hx1]
  have hD : 0<D := by unfold D sharedBFLD; positivity
  have hC₀ : 0<C₀ := by unfold C₀ bflSignedWeight; positivity
  have hC : 0<C := by unfold C bflRoleRowC bflSignedWeight; positivity
  have hL : 0<L := by unfold L; positivity
  have hα : 0<α := by unfold α; positivity
  have hα1 : α≤1 := by unfold α; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [ha])
  have hLive := sharedBFL_state_live (by omega : 12≤N) hM hMcut hBefore
  obtain ⟨hnd,hMass,_ ,hg,hRows⟩ := hLive
  have hQb : ¬sharedBFLQBad N M γ qa z := fun H => hAux (Or.inl (Or.inl H))
  have hOb : ¬outerFamilyBad M N ηO z := fun H => hAux (Or.inl (Or.inr H))
  have hDb : ¬sharedBFLDegreeBad N ηD z := fun H => hAux (Or.inr (Or.inl H))
  have hSb : ¬sharedBFLSideBad M N ηS z := fun H => hAux (Or.inr (Or.inr (Or.inl H)))
  have hQclose : |κ-D|≤2*α*ζ*D := by
    apply le_of_lt
    apply lt_of_not_ge
    intro H
    apply hQb
    refine ⟨hi,?_⟩
    change 2*(α*ζ)*D≤|3*Q/m-D|
    have h : 3*Q/m=κ := by unfold κ rate; ring
    rw [h,←mul_assoc]
    exact H
  have hAζ : 2*α*ζ≤1/512 :=
    (mul_le_mul_of_nonneg_left hζU (by positivity : 0≤2*α)).trans hnumeric.calibration
  obtain ⟨hκR,hκ2,hκGap,hRK⟩ :=
    bflRole_triangle_and_row_calibration D κ ζ α C₀ hD hζ hα.le hα1 hC₀.le hAζ hQclose
  have hκ : 0<κ := (by positivity : 0<D/2).trans_le hκ2
  have hr : 0≤r := by unfold r; positivity
  have hRows' : ∀ ed∈z.graph,|((trackingWedges T z.graph ed).card:ℝ)-κ|≤r :=
    fun e he => hRK _ (hRows e he)
  have hCζ : C*ζ≤1 := (mul_le_mul_of_nonneg_left hζU hC.le).trans hnumeric.cζ
  have hrκ : r≤κ := by
    unfold r
    have h := mul_le_mul_of_nonneg_right hCζ hκ.le
    nlinarith only [h]
  have hE0 : 0≤E := by unfold E bflRoleHostEps bflSignedWeight; positivity
  have hηE : E≤η := by unfold η; linarith only [hE0]
  have hPair : C₀*ζ≤E := by
    have h := mul_le_mul_of_nonneg_left hζU hC₀.le
    have H : 0≤2*x^(-ηD) := by positivity
    change _≤2*x^(-ηD)+C₀*x^(-γ)
    linarith only [h,H]
  have hDeg (v : Fin N) : |(degree z.graph v.val:ℝ)-(N:ℝ)*p|
      ≤E*((N:ℝ)*p) := by
    have H : |(degree z.graph v.val:ℝ)-(N:ℝ)*p|≤2*x^(-ηD)*((N:ℝ)*p) := by
      refine le_of_lt (lt_of_not_ge ?_)
      intro h
      exact hDb ⟨v.val,Finset.mem_range.mpr v.isLt,hi,h⟩
    apply H.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change 2*x^(-ηD)≤2*x^(-ηD)+C₀*x^(-γ)
    exact le_add_of_nonneg_right (by positivity)
  have hDpos : x^(2/(M:ℝ))≤D := hscl.DLower
  have hPD : D≤x*p := by
    change x*p^2≤x*p
    have hp₂ : p^2≤p := by nlinarith only [mul_le_mul_of_nonneg_left hscl.pOne hp.le]
    exact mul_le_mul_of_nonneg_left hp₂ hx.le
  have hRound : L+1≤x^(2/(M:ℝ)-ηD) := by
    have H : 1/x^(2/(M:ℝ)-ηD)≤1/(L+1) := by
      rw [one_div,←Real.rpow_neg hx.le]
      exact hnumeric.hostRound
    exact (one_div_le_one_div (by positivity) (by positivity)).mp H
  have hRound' : L+1≤(η-E)*D := by
    have hE : x^(-ηD)≤η-E := by
      unfold η E bflRoleHostEps
      have H : 0≤C₀*x^(-γ) := by positivity
      have H' : 0≤x^(-ηD) := by positivity
      nlinarith only [H,H']
    have H : x^(2/(M:ℝ)-ηD)=x^(-ηD)*x^(2/(M:ℝ)) := by
      rw [←Real.rpow_add hx]
      congr 1
      ring
    rw [H] at hRound
    exact hRound.trans (mul_le_mul hE hDpos (by positivity) (sub_nonneg.mpr hηE))
  have hPdeg : L+1≤(η-E)*(x*p) :=
    hRound'.trans (mul_le_mul_of_nonneg_left hPD (sub_nonneg.mpr hηE))
  have hWidth (l : List LadderLetter) (hLw : BFLBoundedWord M l) :
      ζ*(l.length:ℝ)*(3:ℝ)^(3*M)≤1/512 := by
    have hL' : (l.length:ℝ)≤3*M := by
      have H := BFLBoundedWord_length_le M hM hLw
      have H' : l.length≤3*M := by omega
      exact_mod_cast H'
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity : 0≤(3:ℝ)^(3*M))).trans hnumeric.widths
    exact mul_le_mul hζU hL' (Nat.cast_nonneg _) (by positivity)
  have hInv : 1/(κ*ζ)≤2*x^(-(2/(M:ℝ)-γ)) := by
    have HL : x^(2/(M:ℝ)-γ)/2≤κ*ζ := by
      have H := mul_le_mul_of_nonneg_right hκ2 hζ.le
      have hd := hscl.DζLower
      change x^(2/(M:ℝ)-γ)≤D*ζ at hd
      linarith only [H,hd]
    have Heq : 1/(x^(2/(M:ℝ)-γ)/2)=2*x^(-(2/(M:ℝ)-γ)) := by
      rw [Real.rpow_neg hx.le]
      field_simp [(Real.rpow_pos_of_pos hx (2/(M:ℝ)-γ)).ne']
    rw [←Heq]
    exact one_div_le_one_div_of_le (by positivity) HL
  have hScoll : 1/(κ*ζ)≤1/(32768*L^2) := hInv.trans hnumeric.collision
  have hCollision : L≤κ*ζ/(32768*L) := by
    have hX := (one_div_le_one_div (by positivity : 0<κ*ζ) (by positivity : 0<32768*L^2)).mp hScoll
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hX]
  have hTri : |κ-D|≤κ*ζ/(32768*L) := by
    refine hκGap.trans ?_
    have H := mul_le_mul_of_nonneg_right hnumeric.triang (mul_nonneg hκ.le hζ.le)
    change 4*α*(κ*ζ)≤_
    convert H using 1; ring
  have hNum : L+|κ-D|≤κ*ζ/(16384*L) := by
    have H := add_le_add hCollision hTri
    convert H using 1; ring
  have hML : (N:ℝ)^2*p/4≤(z.graph.toFinset.card:ℝ) := hscl.massLower.trans hMass.ge
  have hNon' : (liveProposals T z.graph).Nonempty := by
    simpa [ordinaryChoices,liveProposals,touches] using hNon
  have Local (ρ : ℝ) (hρ : C*ρ≤1/(16384*L)) : r*ρ≤κ*ζ/(16384*L) := by
    have H := mul_le_mul_of_nonneg_right hρ (mul_nonneg hκ.le hζ.le)
    unfold r
    convert H using 1 <;> ring
  have hInv' : 1/(κ*ζ)≤1/(8192*L^2) :=
    hScoll.trans (one_div_le_one_div_of_le (by positivity) (by
      have H := sq_nonneg L; linarith only [H]))
  exact bflRole_actual_drift_from_small_scalars hM hN a b hab T z
    (fun _ => mem_physicalCompleteOffers) hg hnd hNon' u c s t hs ht hrun hc hW γ sign r η ηO ηS E
    hsign hr hp hζ hm hMass hML hi hOb hSb hnumeric.outer hE0 hnumeric.hosts hηE hPair hDeg
    hPdeg hRound' hWidth hBefore.2.2 hκR hRows' hrκ
    (Local η hnumeric.forward) (Local _ hnumeric.side) (Local _ hnumeric.pool)
    hNum (hscl.rateOverζ.trans hnumeric.curve) hInv' hLo hUp

end JSP960.RemovalTerminalLaw
