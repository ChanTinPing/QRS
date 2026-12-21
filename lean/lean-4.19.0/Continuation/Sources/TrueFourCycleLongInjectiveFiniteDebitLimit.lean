module

public import TrueFourCycleLongInjectiveFullZeroFiniteDebit
public import BookPrivateCavitySameMStaticTrueDegreeGateHostGuardedIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory intervalIntegral JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

def longInjectiveFiniteOrdinaryMean
    (N d : ℕ) (G : Graph) (grad : Edge→ℝ) : ℝ :=
  let T := liveProposals (physicalCompleteOffers N) G
  (∑ e∈G.toFinset,grad e*(∑ τ∈T,∫ b in (0:ℝ)..1,
    (1-b)*degreeGateDirectCurv T d e none 1 τ b))/T.card

theorem longInjective_root_ordinary_integral_close
    (N : ℕ) (G : Graph) (base τ : Offer) (e : Edge) (hOrd : e.1≤e.2)
    (ε : ℝ) (hε : 0<ε) :
    ∃ D,∀ d≥D,
      |(∫ b in (0:ℝ)..1,(1-b)*degreeGateDirectCurv
        (liveProposals (physicalCompleteOffers N) G) d e none 1 τ b)-
        (∫ b in (0:ℝ)..1,(1-b)*degreeGateNativeRootCurvLimit N G e τ base b)|≤ε := by
  let T := liveProposals (physicalCompleteOffers N) G
  let F (d : ℕ) (b : ℝ) := degreeGateDirectCurv T d e none 1 τ b
  let K := degreeGateNativeRootCurvLimit N G e τ base
  have hU : TendstoUniformlyOn F K atTop (Icc (0:ℝ) 1) :=
    degree_gate_native_root_curv_limit N G e τ base hOrd
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hU) ε hε)
  refine ⟨D,?_⟩
  intro d hd
  have hF : IntervalIntegrable (fun b : ℝ=>(1-b)*F d b) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul (degree_gate_curv_continuous _ _ _)).intervalIntegrable _ _
  have hK : IntervalIntegrable (fun b : ℝ=>(1-b)*K b) volume 0 1 :=
    ((continuous_const.sub continuous_id).continuousOn.mul
      (degree_gate_native_root_curv_continuousOn N G e τ base hOrd)).intervalIntegrable_of_Icc zero_le_one
  change |(∫ b in (0:ℝ)..1,(1-b)*F d b)-(∫ b in (0:ℝ)..1,(1-b)*K b)|≤ε
  rw [←intervalIntegral.integral_sub hF hK]
  have HB (b : ℝ) (hb : b∈uIoc (0:ℝ) 1) : ‖(1-b)*F d b-(1-b)*K b‖≤ε := by
    have hb : b∈Set.Icc (0:ℝ) 1 := by
      rw [←Set.uIcc_of_le zero_le_one]
      exact Set.uIoc_subset_uIcc hb
    have HH := (hD d hd b hb).le
    rw [Real.dist_eq] at HH
    have H : |F d b-K b|≤ε := by simpa only [abs_sub_comm] using HH
    rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
    exact (mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hb.2)).trans
      (mul_le_of_le_one_left hε.le (by linarith only [hb.1]))
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one,one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const HB)

theorem longInjective_ordinary_finite_mean_close
    (N : ℕ) (G : Graph) (base : Offer) (hNo : G.Nodup)
    (hSub : ∀ e∈G,e∈physicalCompleteGraph N) (hLabel : ∀ e∈G,e.1<e.2 ∧ e.2<N)
    (hLive : (liveProposals (physicalCompleteOffers N) G).Nonempty)
    (ε : ℝ) (hε : 0<ε) :
    ∃ D,∀ d≥D,
      |longInjectiveFiniteOrdinaryMean N d G (offShortReleaseActualGradient N base G)-
        ordinaryLiveMean (physicalCompleteOffers N)
          (fun _ S τ=>ordinaryPrivateLinearJump N base (ordinaryNominalCenter N) S τ) 0 G|≤
      ε*(∑ e∈G.toFinset,|offShortReleaseActualGradient N base G e|) := by
  classical
  let T := liveProposals (physicalCompleteOffers N) G
  let E := G.toFinset
  let g := offShortReleaseActualGradient N base G
  let F (d : ℕ) (e : Edge) (τ : Offer) := ∫ b in (0:ℝ)..1,(1-b)*degreeGateDirectCurv T d e none 1 τ b
  let K (e : Edge) (τ : Offer) := ∫ b in (0:ℝ)..1,(1-b)*degreeGateNativeRootCurvLimit N G e τ base b
  have hLocal (e : E) (τ : T) : ∃ D,∀ d≥D,|F d e.val τ.val-K e.val τ.val|≤ε :=
    longInjective_root_ordinary_integral_close N G base τ.val e.val
      (hLabel e.val (List.mem_toFinset.mp e.property)).1.le ε hε
  let f (e : E) (τ : T) := (hLocal e τ).choose
  let D : ℕ := Finset.univ.sup (fun e : E=>Finset.univ.sup (f e))
  refine ⟨D,?_⟩
  intro d hd
  rw [ordinary_private_linear_physical_curvature N base (ordinaryNominalCenter N) G hNo hSub hLabel]
  simp_rw [longInjective_ordinary_gradient_exact N base G]
  change |(∑ e∈E,g e*(∑ τ∈T,F d e τ))/(T.card:ℝ)-
      (∑ e∈E,g e*(∑ τ∈T,K e τ))/(T.card:ℝ)|≤_
  have hT : 0<(T.card:ℝ) := by exact_mod_cast hLive.card_pos
  rw [←sub_div,abs_div,abs_of_pos hT,div_le_iff₀ hT,←sum_sub_distrib]
  have hPoint (e : Edge) (he : e∈E) : |g e*(∑ τ∈T,F d e τ)-g e*(∑ τ∈T,K e τ)|≤
      |g e| * ((T.card:ℝ)*ε) := by
    rw [←mul_sub,abs_mul,←sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [show (T.card:ℝ)*ε=∑ _τ∈T,ε by simp [nsmul_eq_mul] ]
    refine sum_le_sum (fun τ ht=>?_ )
    let w : E := ⟨e,he⟩
    let j : T := ⟨τ,ht⟩
    have h₁ : f w j≤Finset.univ.sup (f w) := Finset.le_sup (Finset.mem_univ _)
    have h₂ : (Finset.univ.sup (f w))≤D :=
      Finset.le_sup (f:=fun e : E=>Finset.univ.sup (f e)) (Finset.mem_univ w)
    exact (hLocal w j).choose_spec d (h₁.trans (h₂.trans hd))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hPoint).trans_eq ?_)
  rw [←Finset.sum_mul]
  ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
