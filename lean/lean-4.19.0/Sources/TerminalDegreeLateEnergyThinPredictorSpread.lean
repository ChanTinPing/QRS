module

public import BookPrivateCavitySameMStaticTrueDegreeAuxLogSize
public import TerminalDegreeLateEnergyThinPredictorGuard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut
open Filter Asymptotics Real
open scoped Topology
noncomputable section

def degreeAuxPortableEps (cutoff : ℝ) (N : ℕ) (a r : ℝ) : ℝ :=
  2*(N:ℝ)^(-a)+r/(N:ℝ)^(2*cutoff)

def degreeAuxPortableErr (cutoff : ℝ) (N : ℕ) (a r m : ℝ) : ℝ :=
  2*r*(8*((N:ℝ)^(-a)+1/m)+degreeAuxB N a r m)+r*(degreeAuxPortableEps cutoff N a r+3/m)

theorem aux_portable_cut_log {cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (N h : ℕ) (hN : 12≤N) (hh : h≤(JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N)) :
    let p:=degreeAuxMass N h/degreeAuxMass N 0
    0<p ∧ p≤1 ∧ -Real.log p≤Real.log (N:ℝ) := by
  intro p
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hh' : (h:ℝ)≤(JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N) := by exact_mod_cast hh
  have hmH : 0<degreeAuxMass N ((JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N)) :=
    (Real.rpow_pos_of_pos hn (1/2)).trans_le ((integer_cut_log_and_edges
      hc0 hc1 hN).1)
  have hmHh : degreeAuxMass N ((JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N))≤degreeAuxMass N h := by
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
  have hc := (integer_cut_log_and_edges hc0 hc1 hN).2.2
  have hc' : Real.log (degreeAuxMass N 0)-Real.log (degreeAuxMass N ((JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N)))≤
    (1:ℝ)/2*Real.log (N:ℝ) := by simpa [degreeAuxMass] using hc
  dsimp [p]
  rw [Real.log_div hmh.ne' hm0.ne']
  have h := Real.log_le_log hmH hmHh
  linarith

theorem degree_aux_portable_cut_relative {cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (N h : ℕ) (hN : 12≤N) (hh : h≤(JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N))
    (a : ℝ) (good : ℕ→Graph→Prop)
    (hGood : ∀ i G,good i G → portableLiveRowGuard cutoff N ((N:ℝ)^(-a)) i G)
    (F : Finset Edge) (hF : F⊆(physicalCompleteGraph N).toFinset) :
    let r := (F.card:ℝ)
    let m := degreeAuxMass N ((JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N))
    let p := degreeAuxMass N h/degreeAuxMass N 0
    let err := Real.log (N:ℝ)*degreeAuxPortableErr cutoff N a r m
    r+3≤m → 4≤m → (N:ℝ)^(-a)≤1/2 → degreeAuxPortableEps cutoff N a r≤1 →
    degreeAuxB N a r m≤1/2 → err≤1/2 →
    let μ:= degreeAuxMean (physicalCompleteOffers N) good (degreeAuxSeedPay F)
      h 0 ⟨physicalCompleteGraph N,false⟩
    1-err≤μ/p^r ∧ μ/p^r≤1+2*err := by
  intro r m p err hmass hm hδ hε hb he μ
  let δ := (N:ℝ)^(-a)
  let ε := degreeAuxPortableEps cutoff N a r
  let β := degreeAuxBeta N a r m
  let b := degreeAuxB N a r m
  have hr : 0≤r := by dsimp [r]; positivity
  have hd : 0≤δ := by dsimp [δ]; positivity
  have hε0 : 0≤ε := by unfold ε degreeAuxPortableEps; positivity
  have hb0 : 0≤b := by unfold b degreeAuxB degreeAuxBeta; positivity
  have hEr : 0≤degreeAuxPortableErr cutoff N a r m := by
    unfold degreeAuxPortableErr
    change 0≤2*r*(8*(δ+1/m)+b)+r*(ε+3/m)
    positivity
  obtain ⟨hβ,hβF,hLo,hHi⟩ := aux_inflation_exponent_budget hr hm hd hδ hε0
  change r*((1+δ)/(1-δ))≤β at hβ
  change r*m≤β*(m-2) at hβF
  have hm0 : 0<m := by linarith
  have hβ3 : 3*β<m := by
    have hs : b<1 := hb.trans_lt (by norm_num)
    exact (div_lt_one hm0).mp hs
  have hP := degree_aux_prefix_relative_powers N ((JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N)) h hh
    good F hF hmass (by linarith) δ ε β hd (hδ.trans_lt (by norm_num)) hε0 hε
    hβ hβF hβ3 ?_
  · obtain ⟨hp,hp1,hLog⟩ := aux_portable_cut_log hc0 hc1 N h hN hh
    have hE1 : 2*r*(8*(δ+1/m)+b)≤degreeAuxPortableErr cutoff N a r m := by
      unfold degreeAuxPortableErr
      change 2*r*(8*(δ+1/m)+b)≤2*r*(8*(δ+1/m)+b)+r*(ε+3/m)
      exact le_add_of_nonneg_right (by positivity)
    have hE2 : r*(ε+3/m)≤degreeAuxPortableErr cutoff N a r m := by
      unfold degreeAuxPortableErr
      change r*(ε+3/m)≤2*r*(8*(δ+1/m)+b)+r*(ε+3/m)
      exact le_add_of_nonneg_left (by positivity)
    exact aux_relative_of_exponent_window hp hp1 hLog hEr he ((hLo hb).trans hE1)
      (hHi.trans hE2) hP
  · intro i _ z _ hz
    have hL := hGood i z.graph hz.2.1
    obtain ⟨_,_,_,Y,hY,hRow⟩ := t4_arbitrary_cut_good_rows hc0 hc1 N hN a i z.graph hL.1 hL.2.1 hL.2.2
    have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hY0 := (Real.rpow_pos_of_pos hN0 (2*cutoff)).trans_le hY
    refine ⟨Y,hY0,?_,hRow⟩
    have hC : (F.card.choose 2:ℝ)≤r*r := by
      rw [Nat.cast_choose_two]
      change r*(r-1)/2≤r*r
      nlinarith only [hr,mul_nonneg hr hr]
    have hRatio : 1≤Y/(N:ℝ)^(2*cutoff) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hN0 _)).mpr (by simpa using hY)
    have hBound := mul_le_mul_of_nonneg_left hRatio (mul_nonneg hr hr)
    have hEq : (r*r)*(Y/(N:ℝ)^(2*cutoff))+2*δ*r*Y=ε*r*Y := by
      unfold ε degreeAuxPortableEps δ
      ring
    change 2*δ*r*Y+(F.card.choose 2:ℝ)≤_
    linarith only [hC,hEq,hBound]

theorem degree_aux_portable_logsize_relative {a c cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*cutoff) (hcm : 6*c≤1/2)
    (K : ℝ) (good : ℕ→ℕ→Graph→Prop)
    (hGood : ∀ N i G,good N i G → portableLiveRowGuard cutoff N ((N:ℝ)^(-a)) i G) :
    ∀ᶠ N : ℕ in atTop, ∀ h≤(JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N), ∀ F : Finset Edge,
    F⊆(physicalCompleteGraph N).toFinset → (F.card:ℝ)≤K*(Real.log (N:ℝ))^2 →
    let p := degreeAuxMass N h/degreeAuxMass N 0
    let μ := degreeAuxMean (physicalCompleteOffers N) (good N) (degreeAuxSeedPay F)
      h 0 ⟨physicalCompleteGraph N,false⟩
    1-(N:ℝ)^(-c)≤μ/p^(F.card:ℝ) ∧ μ/p^(F.card:ℝ)≤1+2*(N:ℝ)^(-c) := by
  have hCast : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := ((isLittleO_log_rpow_atTop hc).comp_tendsto hCast).bound one_pos
  have hSq := ((IsLittleO.const_mul_left (isLittleO_log_rpow_rpow_atTop (2:ℝ) hc) K).comp_tendsto hCast).bound one_pos
  have hHund := ((tendsto_rpow_atTop hc).comp hCast).eventually_ge_atTop 100
  filter_upwards [hLog,hSq,hHund,eventually_ge_atTop (12:ℕ)] with N hLog hSq hx hN
  intro h hh F hF hr
  let x : ℝ := (N:ℝ)^c
  let m := degreeAuxMass N ((JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N))
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hN0 : 0<(N:ℝ) := by linarith
  have hx0 : 0<x := by dsimp [x]; positivity
  have hmM : (N:ℝ)^((1:ℝ)/2)≤m := (integer_cut_log_and_edges
    hc0 hc1 hN).1
  have hm0 : 0<m := (Real.rpow_pos_of_pos hN0 _).trans_le hmM
  have hx6 : x^6=(N:ℝ)^(6*c) := by
    unfold x
    rw [mul_comm 6 c, Real.rpow_mul hN0.le]
    exact (Real.rpow_natCast ((N:ℝ)^c) 6).symm
  have hR (z : ℝ) (hz : 6*c≤z) : x^6≤(N:ℝ)^z := by
    rw [hx6]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hz
  have hinv : 1/m≤1/x^6 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
    ((hR _ hcm).trans hmM)
  have hd : (N:ℝ)^(-a)≤1/x^6 := by
    rw [Real.rpow_neg hN0.le,←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (hR _ hca)
  have hw : 1/(N:ℝ)^(2*cutoff)≤1/x^6 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (hR _ hcw)
  change ‖Real.log (N:ℝ)‖ ≤ 1*‖x‖ at hLog
  change ‖K*(Real.log (N:ℝ))^(2:ℝ)‖ ≤ 1*‖x‖ at hSq
  rw [Real.rpow_two] at hSq
  have hL : Real.log (N:ℝ)≤x := (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_pos hx0] using hLog)
  have hrx : (F.card:ℝ)≤x := hr.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_pos hx0,abs_mul] using hSq))
  have hnum := aux_poly_numeric hx (Nat.cast_nonneg (α:=ℝ) F.card) hrx hL hm0 hinv
    (Real.rpow_nonneg hN0.le _) hd (by positivity : 0≤1/(N:ℝ)^(2*cutoff)) hw
  have heq : (N:ℝ)^(-c)=1/x := by
    rw [Real.rpow_neg hN0.le, one_div]
  change 100≤x at hx
  have hOne : 1/x≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  simp only [div_eq_mul_inv,one_mul] at hnum
  obtain ⟨hmass,hm4,hdel,heps,hbeta,herr⟩ := hnum
  have ha1 : (N:ℝ)^(-a)≤1/2 := by simpa [one_div] using hdel
  have hCert := degree_aux_portable_cut_relative hc0 hc1 N h hN hh a (good N) (hGood N) F hF hmass hm4 ha1
    (by simpa [degreeAuxPortableEps,div_eq_mul_inv] using heps)
    (by simpa [degreeAuxB,degreeAuxBeta,div_eq_mul_inv] using hbeta) (by
      have ht := herr.trans (by
        simp only [one_div] at hOne
        exact hOne)
      simpa [degreeAuxPortableErr,degreeAuxPortableEps,degreeAuxB,degreeAuxBeta,div_eq_mul_inv] using ht)
  have hE : Real.log (N:ℝ)*degreeAuxPortableErr cutoff N a (F.card:ℝ) m ≤ 1/x := by
    simpa [degreeAuxPortableErr,degreeAuxPortableEps,degreeAuxB,degreeAuxBeta,div_eq_mul_inv] using herr
  dsimp only at hCert ⊢
  rw [heq]
  have hLow : 1-1/x≤1-Real.log (N:ℝ)*degreeAuxPortableErr cutoff N a (F.card:ℝ) m := by linarith only [hE]
  exact ⟨hLow.trans hCert.1,hCert.2.trans (by linarith only [hE])⟩
#print axioms degree_aux_portable_logsize_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
