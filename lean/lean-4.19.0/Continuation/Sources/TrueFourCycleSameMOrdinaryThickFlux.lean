module

public import TrueFourCycleSameMOrdinaryThickPrivateRate
public import TrueFourCycleSameMOrdinaryThickAdjacencyCosts
@[expose] public section

/-! Source-only fixed-host occupied flux bound; the average accepted
triangle count remains the actual one on the same live catalogue. -/
namespace JSP960.TrueFourCycle
open Finset Real JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

theorem ordinary_thick_mean_codegree_difference (T : Finset Offer) (G : Graph)
    (g₀ b : ℝ) (hG : G.toFinset.Nonempty)
    (hRow : ∀ e∈G.toFinset, |((trackingWedges T G e).card:ℝ)-g₀|≤b) :
    |3*((liveProposals T G).card:ℝ)/(G.toFinset.card:ℝ)-g₀|≤b := by
  have hM : 0<(G.toFinset.card:ℝ) := by exact_mod_cast card_pos.mpr hG
  have H : (∑ e∈G.toFinset,(((trackingWedges T G e).card:ℝ)-g₀))=
      3*((liveProposals T G).card:ℝ)-(G.toFinset.card:ℝ)*g₀ := by
    rw [sum_sub_distrib,liveProposals_card_via_codegrees,sum_const,nsmul_eq_mul]
  have hh := (abs_sum_le_sum_abs
    (fun e=>((trackingWedges T G e).card:ℝ)-g₀) G.toFinset).trans (sum_le_sum hRow)
  rw [H,sum_const,nsmul_eq_mul] at hh
  have hEq : |3*((liveProposals T G).card:ℝ)/(G.toFinset.card:ℝ)-g₀| =
      |3*((liveProposals T G).card:ℝ)-(G.toFinset.card:ℝ)*g₀|/(G.toFinset.card:ℝ) := by
    calc
      _ = |(3*((liveProposals T G).card:ℝ)-(G.toFinset.card:ℝ)*g₀)/(G.toFinset.card:ℝ)| := by
        congr 1
        field_simp [hM.ne']
      _ = _ := by rw [abs_div,abs_of_pos hM]
  rw [hEq]
  apply (div_le_iff₀ hM).mpr
  exact hh.trans_eq (mul_comm _ _)

theorem ordinary_thick_occupied_defect_numbers (N d k P Q : ℝ)
    (hN : 0<N) (hd : 1≤d) (hk : 1≤k) (hP : 1≤P)
    (hQ : N*d*k^2/18≤Q) :
    let R := 8*P*d*k
    let F := 32*P^2*N*d^2
    let M := 12*P^2*N*d*k^2
    let L := 6*P*N*d*k
    ((1/2:ℝ)*(√M*√(R*F)+2*(2*(4*d)+4)*L))/Q≤4096*P^3*d/√k := by
  intro R F M L
  have hd0 : 0<d := zero_lt_one.trans_le hd
  have hk0 : 0<k := zero_lt_one.trans_le hk
  have hP0 : 0<P := zero_lt_one.trans_le hP
  have hQ0 : 0<Q := (show 0<N*d*k^2/18 by positivity).trans_le hQ
  have hkS : 0<√k := Real.sqrt_pos.mpr hk0
  have hS : 1≤√k := (Real.le_sqrt (by norm_num) hk0.le).mpr (by simpa only [one_pow] using hk)
  have hK2 : (√k)^2=k := Real.sq_sqrt hk0.le
  have hR : 0≤R := by unfold R; positivity
  have hF : 0≤F := by unfold F; positivity
  have hM : 0≤M := by unfold M; positivity
  have hG : √M*√(R*F)≤64*P^3*N*d^2*k*√k := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity)
    rw [mul_pow,Real.sq_sqrt hM,Real.sq_sqrt (mul_nonneg hR hF),mul_pow,hK2]
    have H : M*(R*F)=3072*P^5*(N^2*d^4*k^3) := by unfold M R F; ring
    have H' : (64*P^3*N*d^2*k)^2*k=4096*P^6*(N^2*d^4*k^3) := by ring
    rw [H,H']
    have hPow : P^5≤P^6 := pow_le_pow_right₀ hP (by norm_num)
    have hTerm : 0≤N^2*d^4*k^3 := by positivity
    have hA := mul_le_mul_of_nonneg_right hPow (show 0≤3072*(N^2*d^4*k^3) by positivity)
    have hB := mul_nonneg (show 0≤1024*P^6 by positivity) hTerm
    nlinarith only [hA,hB]
  have hB : 2*(2*(4*d)+4)*L≤144*P^3*N*d^2*k*√k := by
    unfold L
    have H : 2*(2*(4*d)+4)*(6*P*N*d*k)≤144*P*N*d^2*k := by
      nlinarith only [mul_nonneg (show 0≤48*P*N*d*k by positivity) (sub_nonneg.mpr hd)]
    have hP3 : P≤P^3 := by simpa only [pow_one] using pow_le_pow_right₀ hP (show 1≤3 by norm_num)
    refine H.trans ?_
    calc
      _ ≤ 144*P^3*N*d^2*k := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hS
  have hTot : (1/2:ℝ)*(√M*√(R*F)+2*(2*(4*d)+4)*L)≤104*P^3*N*d^2*k*√k := by
    linarith only [hG,hB]
  calc
    _ ≤ (104*P^3*N*d^2*k*√k)/Q := div_le_div_of_nonneg_right hTot hQ0.le
    _ ≤ (104*P^3*N*d^2*k*√k)/(N*d*k^2/18) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hQ
    _ = 1872*P^3*d/√k := by
      field_simp [hN.ne',hd0.ne',hk0.ne',hkS.ne']
      linear_combination (1872*P^3*N*d^2*k) * hK2
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [show 0≤P^3*d by positivity]) hkS.le

#print axioms ordinary_thick_mean_codegree_difference
#print axioms ordinary_thick_occupied_defect_numbers
end
end JSP960.TrueFourCycle
