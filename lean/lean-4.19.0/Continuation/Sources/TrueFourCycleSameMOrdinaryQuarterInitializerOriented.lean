module

public import TrueFourCycleSameMOrdinaryThickRawActual
public import TrueFourCycleSameMOrdinaryThickRawOriented
public import TrueFourCycleSameMOrdinaryQuarterPrivateAbsoluteRate
public import TrueFourCycleSameMOrdinaryAbsoluteWindow
@[expose] public section

/-! Source only. Both orientations of the private quarter initializer
on the genuine accepted rank and the original base guard. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1200000 in
theorem eventually_ordinary_quarter_private_initial_oriented_tail {a v : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000)
    (ε : ℝ) (hε : 0<ε) (s : ℝ) (hsOrientation : |s|=1) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ base : Offer,
      let T := physicalCompleteOffers n
      let A := actualCut (1/4:ℝ) n
      let u := (ε/4)*(n:ℝ)^(3/2:ℝ)
      prob (actualRankLaw T) (ordinaryNativeSignedPrefixPrivateBad n r A a base
        (ordinaryNominalCenter n) s (ε*(n:ℝ)^(3/2:ℝ))) ≤
      3*(n:ℝ)^(-(1:ℝ))+(262144^2:ℝ)*(n:ℝ)^(9/4:ℝ)/u^2+
        2147483648*(n:ℝ)^(7/5:ℝ)/u := by
  filter_upwards [eventually_ordinary_quarter_private_absolute ha ha' hv hv',
    eventually_ordinary_actual_thick_raw_step_rates ha,eventually_ordinary_actual_add_sharp_guard 1 (by norm_num),
    eventual_const_rpow_absorption (c:=32768/ε) (by norm_num : (7/5:ℝ)<3/2),
    eventually_ge_atTop (12:ℕ)] with n hPrivate hSteps hGuard hAbs hn
  intro r base T A u
  let G := physicalCompleteGraph n
  let active := ordinaryThickGood n r a
  let good := fun i S=>active i S ∧ (liveProposals T S).Nonempty
  let P := (n:ℝ)^(1/1000:ℝ)
  have hN : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hN0 : (0:ℝ)<n := zero_lt_one.trans_le hN
  have hP : 1≤P := Real.one_le_rpow hN (by norm_num)
  have hu : 0<u := by unfold u; positivity
  have hLoss : 16384*(n:ℝ)^(7/5:ℝ)≤2*u := by
    have H := mul_le_mul_of_nonneg_left hAbs hε.le
    have H₂ : ε*(32768/ε*((n:ℝ)^(7/5:ℝ)))=32768*(n:ℝ)^(7/5:ℝ) := by field_simp [hε.ne']
    rw [H₂] at H
    unfold u
    linarith only [H]
  have hA : A≤lowerCommonSteps n := ordinary_quarter_cut_le_shared n (by omega)
  have hGate (S : Graph) (i : ℕ) (h : active i S) : (liveProposals T S).Nonempty :=
    degree_gate_t4_good_nonempty n hn a ha i S h.1.1
  let raw (z : ActualRank T) :=
    let w := acceptedTrace A (scan G (rankList z)).2
    decide (traceGood good 0 G w ∧ s*ordinaryThickRawScore n A (host G w)< -2*u)
  let loss (z : ActualRank T) :=
    actualRankGate T A G (degreeGateStrongPrefix n r a) z && !actualRankGate T A G active z
  let bad := ordinaryNativeSignedPrefixPrivateBad n r A a base (ordinaryNominalCenter n) s (ε*(n:ℝ)^(3/2:ℝ))
  have hImp (z : ActualRank T) (hz : bad z=true) : loss z=true ∨ raw z=true := by
    let w := acceptedTrace A (scan G (rankList z)).2
    have hb : traceGood (degreeGateStrongPrefix n r a) 0 G w ∧
        s*ordinaryPrivateC4 n base (ordinaryNominalCenter n) (host G w)< -(ε*(n:ℝ)^(3/2:ℝ)) := of_decide_eq_true hz
    by_cases h : traceGood active 0 G w
    · have hEq : (fun i S=>active i S ∧ (liveProposals T S).Nonempty)=active := by
        funext i S
        exact propext ⟨And.left,fun hh=>⟨hh,hGate S i hh⟩⟩
      have hg' : traceGood good 0 G w := by unfold good; rw [hEq]; exact h
      have hs : active A (host G w) := by
        have H (j : ℕ) (i : ℕ) (S : Graph) (w : PrefixTrace j) :
            traceGood active i S w→active (i+j) (host S w) := by
          induction j generalizing i S with
          | zero => intro H; simpa only [traceGood,host,Nat.add_zero] using H
          | succ j ih =>
            intro H
            have HH := ih (i+1) (advance S w.1) w.2 H.2.2
            simpa only [host,show i+1+j=i+(j+1) by omega] using HH
        simpa only [Nat.zero_add] using H A 0 G w h
      have hp := hPrivate r (host G w) hs base
      have hSigned : |s*(ordinaryPrivateC4 n base (ordinaryNominalCenter n) (host G w)-
          ordinaryThickRawScore n A (host G w))|≤16384*(n:ℝ)^(7/5:ℝ) := by
        rwa [abs_mul,hsOrientation,one_mul]
      have hNeg : s*ordinaryThickRawScore n A (host G w)< -2*u := by
        have H : ε*(n:ℝ)^(3/2:ℝ)=4*u := by unfold u; ring
        rw [H] at hb
        nlinarith only [(abs_le.mp hSigned).1,hb.2,hLoss]
      exact Or.inr (decide_eq_true ⟨hg',hNeg⟩)
    · apply Or.inl
      change (decide (traceGood (degreeGateStrongPrefix n r a) 0 G w) &&
        !decide (traceGood active 0 G w))=true
      simp only [decide_eq_true hb.1,decide_eq_false h,Bool.not_false,Bool.and_self]
  have hRaw : prob (actualRankLaw T) raw≤
      (262144^2:ℝ)*(n:ℝ)^(9/4:ℝ)/u^2+
        1073741824*(P^3*(n:ℝ)^(11/8:ℝ)+(n:ℝ)^(5/4:ℝ))/u :=
    ordinary_true_rank_quarter_raw_oriented_tail n hn active P s hP hsOrientation hu
      (fun i hi S hs=>(hSteps r i hi S hs).1) (fun i hi S hs=>(hSteps r i hi S hs).2)
  have hPow : P^3*(n:ℝ)^(11/8:ℝ)≤(n:ℝ)^(7/5:ℝ) := by
    unfold P
    rw [←Real.rpow_mul_natCast hN0.le,←Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hPow' : (n:ℝ)^(5/4:ℝ)≤(n:ℝ)^(7/5:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hRaw' := hRaw.trans (add_le_add_right
    (div_le_div_of_nonneg_right (show 1073741824*(P^3*(n:ℝ)^(11/8:ℝ)+(n:ℝ)^(5/4:ℝ))≤
      2147483648*(n:ℝ)^(7/5:ℝ) by linarith only [hPow,hPow']) hu.le) _)
  have hl : prob (actualRankLaw T) loss≤3*(n:ℝ)^(-(1:ℝ)) := hGuard A hA r a
  exact (ordinary_finite_prob_union_of_imp (actualRankLaw T) bad loss raw hImp).trans
    ((add_le_add hl hRaw').trans_eq (by ring))

#print axioms eventually_ordinary_quarter_private_initial_oriented_tail
end
end JSP960.TrueFourCycle
