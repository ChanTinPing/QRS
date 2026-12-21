module

public import BookPrivateCavitySameMStaticTrueDegreeAuxEnvelope
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped BigOperators
noncomputable section

def degreeAuxMass (N i : ℕ) : ℝ := (N.choose 2:ℝ)-3*(i:ℝ)

def degreeAuxRatio (N i : ℕ) : ℝ := 1-3/degreeAuxMass N i

theorem degree_aux_power_telescopes (N H n i : ℕ) (hJ : i+n≤H)
    (hM : 0<degreeAuxMass N H) (a : ℝ) :
    degreeAuxStepProduct (fun j=>if j<H then (degreeAuxRatio N j)^a else 0) n i =
      (degreeAuxMass N (i+n)/degreeAuxMass N i)^a := by
  have hp (j : ℕ) (hj : j≤H) : 0<degreeAuxMass N j := by
    have hh : (j:ℝ)≤H := by exact_mod_cast hj
    unfold degreeAuxMass at hM ⊢
    linarith
  induction n generalizing i with
  | zero =>
    simp only [degreeAuxStepProduct,Nat.add_zero]
    rw [div_self (hp i (by omega)).ne',Real.one_rpow]
  | succ n ih =>
    have hi : i<H := by omega
    have hQ : degreeAuxRatio N i=degreeAuxMass N (i+1)/degreeAuxMass N i := by
      unfold degreeAuxRatio
      rw [←div_self (hp i hi.le).ne',←sub_div]
      congr 1
      unfold degreeAuxMass
      push_cast
      ring
    simp only [degreeAuxStepProduct,if_pos hi,hQ,ih (i+1) (by omega)]
    rw [←Real.mul_rpow (div_nonneg (hp (i+1) (by omega)).le (hp i hi.le).le)
      (div_nonneg (hp (i+1+n) (by omega)).le (hp (i+1) (by omega)).le)]
    congr 1
    rw [show i+1+n=i+(n+1) by omega]
    field_simp [(hp (i+1) (by omega)).ne',(hp i hi.le).ne']
    ring

set_option maxHeartbeats 1100000 in
theorem degree_aux_prefix_relative_powers (N H h : ℕ) (hh : h≤H)
    (good : ℕ→Graph→Prop) (F : Finset Edge) (hF : F⊆(physicalCompleteGraph N).toFinset)
    (hMass : (F.card:ℝ)+3≤degreeAuxMass N H) (hMass3 : 3<degreeAuxMass N H)
    (δ ε β : ℝ) (hδ : 0≤δ) (hδ1 : δ<1) (hε : 0≤ε) (hε1 : ε≤1)
    (hβ : (F.card:ℝ)*((1+δ)/(1-δ))≤β)
    (hβF : (F.card:ℝ)*degreeAuxMass N H≤β*(degreeAuxMass N H-2))
    (hβ3 : 3*β<degreeAuxMass N H)
    (hGood : ∀ i<H,∀ z : DegreeAuxState,degreeAuxGeometry N i z→
      degreeAuxTrue (physicalCompleteOffers N) good i z → ∃ Y : ℝ,0<Y ∧
      2*δ*(F.card:ℝ)*Y+(F.card.choose 2:ℝ)≤ε*(F.card:ℝ)*Y ∧
      ∀ e∈z.graph,(1-δ)*Y≤((trackingWedges (physicalCompleteOffers N) z.graph e).card:ℝ) ∧
        ((trackingWedges (physicalCompleteOffers N) z.graph e).card:ℝ)≤(1+δ)*Y) :
    let p := degreeAuxMass N h/degreeAuxMass N 0
    let m := degreeAuxMass N H
    p^(β/(1-3*β/m))≤degreeAuxMean (physicalCompleteOffers N) good (degreeAuxSeedPay F) h 0
      ⟨physicalCompleteGraph N,false⟩ ∧
    degreeAuxMean (physicalCompleteOffers N) good (degreeAuxSeedPay F) h 0
      ⟨physicalCompleteGraph N,false⟩≤p^((F.card:ℝ)*(1-ε)*(1-3/m)) := by
  intro p m
  have hm : 0<m := by
    have h0 : 0≤(F.card:ℝ) := by positivity
    linarith
  have hm2 : 0<m-2 := by
    have h0 : 0≤(F.card:ℝ) := by positivity
    linarith
  have hm3 : 3≤m := hMass3.le
  have hb0 : 0≤β := (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (by linarith))).trans hβ
  have hLim : 3/m<1 := (div_lt_one hm).mpr hMass3
  let A := (F.card:ℝ)*(1-ε)
  let lo := β/(1-3*β/m)
  let hi := A*(1-3/m)
  let T := physicalCompleteOffers N
  have hMle (i : ℕ) (hi : i≤H) : m≤degreeAuxMass N i := by
    have h0 : (i:ℝ)≤H := by exact_mod_cast hi
    unfold m degreeAuxMass
    linarith
  have hb := (div_lt_one hm).mpr hβ3
  have hP := degreeAuxSeed_product_sandwich T good F (degreeAuxGeometry N) H
    (fun i=>if i<H then (degreeAuxRatio N i)^lo else 0)
    (fun i=>if i<H then (degreeAuxRatio N i)^hi else 0)
    (fun i=>by
      dsimp only
      split
      · apply Real.rpow_nonneg
        unfold degreeAuxRatio
        exact sub_nonneg.mpr ((div_le_div_of_nonneg_left (by norm_num) hm (hMle i (by omega))).trans hLim.le)
      · exact le_rfl)
    (fun i=>by
      dsimp only
      split
      · apply Real.rpow_nonneg
        unfold degreeAuxRatio
        exact sub_nonneg.mpr ((div_le_div_of_nonneg_left (by norm_num) hm (hMle i (by omega))).trans hLim.le)
      · exact le_rfl)
    (fun i z hI hz=>degreeAuxGeometry_roster_nonempty N i z hz (by
      have hM := hm3.trans (hMle i hI.le)
      unfold degreeAuxMass at hM
      have hN : (3:ℝ)+3*(i:ℝ)≤(N.choose 2:ℝ) := by linarith
      have hN' : 3+3*i≤N.choose 2 := by exact_mod_cast hN
      omega) good)
    (fun i z _ hz t ht=>degreeAuxGeometry_next N i z hz good t ht)
    ?_ h 0 ⟨physicalCompleteGraph N,false⟩ (by omega) (degreeAuxGeometry_start N) hF
  · rw [degree_aux_power_telescopes N H h 0 (by omega) hm lo,degree_aux_power_telescopes N H h 0 (by omega) hm hi] at hP
    simpa only [Nat.zero_add] using hP
  · intro i z hI hz hs
    have hM : (z.graph.toFinset.card:ℝ)=degreeAuxMass N i := by
      unfold degreeAuxMass
      have h := hz.2.1
      have hh : (z.graph.toFinset.card:ℝ)+3*(i:ℝ)=(N.choose 2:ℝ) := by exact_mod_cast h
      linarith only [hh]
    have hMin := hMle i hI.le
    have hn := hm.trans_le hMin
    have hU : 3/(degreeAuxMass N i)≤3/m := div_le_div_of_nonneg_left (by norm_num) hm hMin
    have hβF' : (F.card:ℝ)*(degreeAuxMass N i)≤β*(degreeAuxMass N i-2) := by
      have hh : (F.card:ℝ)≤β := by
        apply (mul_le_mul_right hm).mp
        exact hβF.trans (mul_le_mul_of_nonneg_left (by linarith) hb0)
      nlinarith only [hβF,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hMin)]
    have hCard : F.card+3≤z.graph.toFinset.card := by
      have hh : (F.card:ℝ)+3≤z.graph.toFinset.card := hM.symm ▸ (hMass.trans hMin)
      exact_mod_cast hh
    have hB :
        (F.card:ℝ)*(z.graph.toFinset.card:ℝ)≤β*((z.graph.toFinset.card:ℝ)-2) := by rwa [hM]
    have hGood' := hGood i hI z hz
    have hE := degree_aux_shared_step_envelope T good i z F hs hz.1 hCard δ ε β hδ hδ1 hε hε1 hβ hB hGood'
    dsimp only at hE
    rw [hM] at hE
    simp only [if_pos hI]
    unfold degreeAuxRatio
    constructor
    · have hL := t4_fractional_stay_step (u:=3/(degreeAuxMass N i)) (β:=β) (H:=3*β/m) (α:=lo)
        (by positivity) (hU.trans_lt hLim) hb0 (by
          rw [show 3*β/m=β*(3/m) by ring]
          exact mul_le_mul_of_nonneg_left hU hb0) hb le_rfl
      exact hL.trans (by simpa only [←mul_div_assoc,mul_comm β 3] using hE.1)
    · apply hE.2.trans
      have h3 : 0≤3/degreeAuxMass N i := by positivity
      have hα : 0≤A := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hε1)
      have hW := aux_nohit_upper_power h3 hU hLim hα
      change Real.exp (-(3*(F.card:ℝ)*(1-ε)/degreeAuxMass N i))≤
        (1-3/degreeAuxMass N i)^hi
      (convert hW using 2; simp only [A, hi]; ring)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
