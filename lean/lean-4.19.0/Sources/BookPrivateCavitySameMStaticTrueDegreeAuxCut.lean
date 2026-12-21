module

public import BookPrivateCavitySameMStaticTrueDegreeAuxBudget
public import BookPrivateCavitySameMStaticPositiveT4Endpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut
noncomputable section

def degreeAuxEps (N : ℕ) (a r : ℝ) : ℝ :=
  2*(N:ℝ)^(-a)+r/(N:ℝ)^(2*sharedCutEta)

def degreeAuxBeta (N : ℕ) (a r m : ℝ) : ℝ :=
  r*(1+8*((N:ℝ)^(-a)+1/m))

def degreeAuxB (N : ℕ) (a r m : ℝ) : ℝ :=
  3*degreeAuxBeta N a r m/m

def degreeAuxErr (N : ℕ) (a r m : ℝ) : ℝ :=
  2*r*(8*((N:ℝ)^(-a)+1/m)+degreeAuxB N a r m)+r*(degreeAuxEps N a r+3/m)

theorem aux_cut_log (N h : ℕ) (hN : 12≤N) (hh : h≤lowerCommonSteps N) :
    let p:=degreeAuxMass N h/degreeAuxMass N 0
    0<p ∧ p≤1 ∧ -Real.log p≤Real.log (N:ℝ) := by
  intro p
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hh' : (h:ℝ)≤lowerCommonSteps N := by exact_mod_cast hh
  have hmH : 0<degreeAuxMass N (lowerCommonSteps N) :=
    (Real.rpow_pos_of_pos hn (1/2)).trans_le ((integer_cut_log_and_edges
      (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN).1)
  have hmHh : degreeAuxMass N (lowerCommonSteps N)≤degreeAuxMass N h := by
    unfold degreeAuxMass
    linarith
  have hmh0 : degreeAuxMass N h≤degreeAuxMass N 0 := by
    unfold degreeAuxMass
    push_cast
    have hh0 : 0≤(h:ℝ) := by positivity
    linarith
  have hm0 := hmH.trans_le (hmHh.trans hmh0)
  have hmh := hmH.trans_le hmHh
  refine ⟨div_pos hmh hm0,(div_le_one hm0).mpr hmh0,?_⟩
  have hc := (integer_cut_log_and_edges (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN).2.2
  have hc' : Real.log (degreeAuxMass N 0)-Real.log (degreeAuxMass N (lowerCommonSteps N))≤
    (1:ℝ)/2*Real.log (N:ℝ) := by simpa [degreeAuxMass,lowerCommonSteps] using hc
  dsimp [p]
  rw [Real.log_div hmh.ne' hm0.ne']
  have h := Real.log_le_log hmH hmHh
  linarith

theorem degree_aux_actual_cut_relative (N h : ℕ) (hN : 12≤N) (hh : h≤lowerCommonSteps N)
    (a : ℝ) (F : Finset Edge) (hF : F⊆(physicalCompleteGraph N).toFinset) :
    let r := (F.card:ℝ)
    let m := degreeAuxMass N (lowerCommonSteps N)
    let p := degreeAuxMass N h/degreeAuxMass N 0
    let err := Real.log (N:ℝ)*degreeAuxErr N a r m
    r+3≤m → 4≤m → (N:ℝ)^(-a)≤1/2 → degreeAuxEps N a r≤1 →
    degreeAuxB N a r m≤1/2 → err≤1/2 →
    let μ:= degreeAuxMean (physicalCompleteOffers N) (t4ActualGood N a) (degreeAuxSeedPay F)
      h 0 ⟨physicalCompleteGraph N,false⟩
    1-err≤μ/p^r ∧ μ/p^r≤1+2*err := by
  intro r m p err hmass hm hδ hε hb he μ
  let δ := (N:ℝ)^(-a)
  let ε := degreeAuxEps N a r
  let β := degreeAuxBeta N a r m
  let b := degreeAuxB N a r m
  have hr : 0≤r := by dsimp [r]; positivity
  have hd : 0≤δ := by dsimp [δ]; positivity
  have hε0 : 0≤ε := by unfold ε degreeAuxEps; positivity
  have hb0 : 0≤b := by unfold b degreeAuxB degreeAuxBeta; positivity
  have hEr : 0≤degreeAuxErr N a r m := by
    unfold degreeAuxErr
    change 0≤2*r*(8*(δ+1/m)+b)+r*(ε+3/m)
    positivity
  obtain ⟨hβ,hβF,hLo,hHi⟩ := aux_inflation_exponent_budget hr hm hd hδ hε0
  change r*((1+δ)/(1-δ))≤β at hβ
  change r*m≤β*(m-2) at hβF
  have hm0 : 0<m := by linarith
  have hβ3 : 3*β<m := by
    have hs : b<1 := hb.trans_lt (by norm_num)
    exact (div_lt_one hm0).mp hs
  have hP := degree_aux_prefix_relative_powers N (lowerCommonSteps N) h hh
    (t4ActualGood N a) F hF hmass (by linarith) δ ε β hd (hδ.trans_lt (by norm_num)) hε0 hε
    hβ hβF hβ3 ?_
  · obtain ⟨hp,hp1,hLog⟩ := aux_cut_log N h hN hh
    have hE1 : 2*r*(8*(δ+1/m)+b)≤degreeAuxErr N a r m := by
      unfold degreeAuxErr
      change 2*r*(8*(δ+1/m)+b)≤2*r*(8*(δ+1/m)+b)+r*(ε+3/m)
      exact le_add_of_nonneg_right (by positivity)
    have hE2 : r*(ε+3/m)≤degreeAuxErr N a r m := by
      unfold degreeAuxErr
      change r*(ε+3/m)≤2*r*(8*(δ+1/m)+b)+r*(ε+3/m)
      exact le_add_of_nonneg_left (by positivity)
    exact aux_relative_of_exponent_window hp hp1 hLog hEr he ((hLo hb).trans hE1)
      (hHi.trans hE2) hP
  · intro i _ z _ hz
    obtain ⟨_,_,_,Y,hY,hRow⟩ := t4_actual_good_rows N hN a i z.graph hz.2.1
    have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hY0 := (Real.rpow_pos_of_pos hN0 (2*sharedCutEta)).trans_le hY
    refine ⟨Y,hY0,?_,hRow⟩
    have hC : (F.card.choose 2:ℝ)≤r*r := by
      rw [Nat.cast_choose_two]
      change r*(r-1)/2≤r*r
      nlinarith only [hr,mul_nonneg hr hr]
    have hRatio : 1≤Y/(N:ℝ)^(2*sharedCutEta) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hN0 _)).mpr (by simpa using hY)
    have hBound := mul_le_mul_of_nonneg_left hRatio (mul_nonneg hr hr)
    have hEq : (r*r)*(Y/(N:ℝ)^(2*sharedCutEta))+2*δ*r*Y=ε*r*Y := by
      unfold ε degreeAuxEps δ
      ring
    change 2*δ*r*Y+(F.card.choose 2:ℝ)≤_
    linarith only [hC,hEq,hBound]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
