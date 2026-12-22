module

public import TerminalDegreeLateEnergyThinSameMRankC4
public import TrueFourCycleNativeTerminalCanonicalNoise
public import BookPrivateCavitySameMStaticPositiveRootTemplateTransfer
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter JSP960.CodegreeMomentAssembly Finset JSP960.BookSingleSurvival.PrefixMixture JSP960.TrueFourCycle
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookJointSurvival
open JSP960.BookPrivateCavity MeasureTheory JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.JointRankLaw
open scoped BigOperators Classical
noncomputable section

def c4Interpolate (x : ℝ) (f : ℝ→ℝ) : ℝ :=
  ((4*x-1)*(4*x-2)*(4*x-3)*(4*x-4))/24*f 0 -
  (4*x*(4*x-2)*(4*x-3)*(4*x-4))/6*f (1/4) +
  (4*x*(4*x-1)*(4*x-3)*(4*x-4))/4*f (1/2) -
  (4*x*(4*x-1)*(4*x-2)*(4*x-4))/6*f (3/4) +
  (4*x*(4*x-1)*(4*x-2)*(4*x-3))/24*f 1

theorem c4_interpolate_four_affines (x c a b d e : ℝ) :
    c4Interpolate x (fun y=>(a-c*y)*(b-c*y)*(d-c*y)*(e-c*y))=
    (a-c*x)*(b-c*x)*(d-c*x)*(e-c*x) := by
  unfold c4Interpolate
  ring

theorem c4_interpolate_sum {I : Type*} (s : Finset I) (x : ℝ) (f : I→ℝ→ℝ) :
    c4Interpolate x (fun y=>∑ i∈s,f i y)=∑ i∈s,c4Interpolate x (f i) := by
  unfold c4Interpolate
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]

theorem c4_interpolate_div (x c : ℝ) (f : ℝ→ℝ) :
    c4Interpolate x (fun y=>f y/c) = c4Interpolate x f/c := by
  unfold c4Interpolate
  ring

theorem c4_interpolate_sub (x : ℝ) (f g : ℝ→ℝ) :
    c4Interpolate x (fun y=>f y-g y)=c4Interpolate x f-c4Interpolate x g := by
  unfold c4Interpolate
  ring

theorem c4_interpolate_mul (x c : ℝ) (f : ℝ→ℝ) :
    c4Interpolate x (fun y=>c*f y) = c*c4Interpolate x f := by
  unfold c4Interpolate
  ring

theorem c4_interpolate_const_zero (x : ℝ) : c4Interpolate x (fun _=>0)=0 := by
  simp [c4Interpolate]

theorem c4_interpolate_signedC4 {V : Type*} [Fintype V] [DecidableEq V] (A : V→V→Bool) (x c : ℝ) :
    signedC4 (centeredAdjacency A (c*x))=
      c4Interpolate x (fun y=>signedC4 (centeredAdjacency A (c*y))) := by
  classical
  unfold signedC4
  rw [c4_interpolate_div]
  congr 1
  simp only [c4_interpolate_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  by_cases h : distinctCycle a b d e
  · have h' := h
    unfold distinctCycle at h'
    simp only [h,ite_eq_left,cycleWeight,centeredAdjacency,ite_eq_right h'.1,ite_eq_right h'.2.2.2.1,
      ite_eq_right h'.2.2.2.2.2,ite_eq_right h'.2.2.1.symm]
    exact (c4_interpolate_four_affines x c _ _ _ _).symm
  · simp [h,c4_interpolate_const_zero]

theorem c4_interpolate_nativeLateNoise (n : ℕ) (x c : ℝ) (r : ActualRank (physicalCompleteOffers n)) :
    nativeC4OriginalLateNoise n (c*x) r = c4Interpolate x (fun y=>nativeC4OriginalLateNoise n (c*y) r) := by
  let G := JSP960.BookSingleSurvival.PrefixMixture.host (physicalCompleteGraph n) (nativeC4OriginalPrefix n r)
  let T := physicalCompleteOffers n
  have hMean (y : ℝ) : nativeTerminalC4Mean n T G (c*y)=
      mean (suffixLaw T G) (fun u=>nativeTerminalC4Score n (suffixTerminal T G u) (c*y)) := by
    exact exact_suffix_c4_functional n T G (c*y) id
  simp only [nativeC4OriginalLateNoise,c4_interpolate_sub]
  change nativeTerminalC4Score n _ (c*x)-nativeTerminalC4Mean n T G (c*x)=_
  rw [show nativeTerminalC4Score n (actualRankTerminal T (physicalCompleteGraph n) r) (c*x)=_ from
    c4_interpolate_signedC4 _ x c,hMean]
  congr 1
  change _=c4Interpolate x (fun y=>nativeTerminalC4Mean n T G (c*y))
  simp_rw [hMean]
  unfold mean
  rw [c4_interpolate_sum]
  apply sum_congr rfl
  intro u _
  rw [c4_interpolate_mul]
  congr 1
  exact c4_interpolate_signedC4 _ x c

theorem c4_interp_abs_bound (x K : ℝ) (f : ℝ→ℝ) (hx0 : 0≤x) (hx1 : x≤1)
    (hK : ∀ i : Fin 5, |f ((i.val:ℝ)/4)|≤K) :
    |c4Interpolate x f| ≤ 1280*K := by
  have H (i : ℝ) (hi : 0 ≤ i) (hj : i≤4) : |4*x-i|≤4 := by
    apply abs_le.mpr
    constructor <;> linarith
  have H0 : |4*x|≤4 := by simpa using H 0 (by norm_num) (by norm_num)
  have H1 := H 1 (by norm_num) (by norm_num)
  have H2 := H 2 (by norm_num) (by norm_num)
  have H3 := H 3 (by norm_num) (by norm_num)
  have H4 := H 4 (by norm_num) (by norm_num)
  have h (a b c d z t : ℝ) (ha : |a|≤4) (hb : |b|≤4) (hc : |c|≤4) (hd : |d|≤4)
      (hz : |z|≤K) (ht : 1≤t) : |a*b*c*d/t*z|≤256*K := by
    have ht0 : 0<t := by linarith
    simp only [abs_mul,abs_div,abs_of_pos ht0]
    apply mul_le_mul _ hz (abs_nonneg _) (by norm_num)
    calc
      _ ≤ |a| *|b| *|c| *|d| := div_le_self (by positivity) ht
      _ ≤ 4*4*4*4 := by gcongr
      _ = 256 := by norm_num
  have a := h (4*x-1) (4*x-2) (4*x-3) (4*x-4) (f 0) 24 H1 H2 H3 H4
    (by simpa using hK ⟨0,by decide⟩) (by norm_num)
  have b := h (4*x) (4*x-2) (4*x-3) (4*x-4) (f (1/4)) 6 H0 H2 H3 H4
    (by simpa using hK ⟨1,by decide⟩) (by norm_num)
  have c := h (4*x) (4*x-1) (4*x-3) (4*x-4) (f (1/2)) 4 H0 H1 H3 H4
    (by convert hK ⟨2,by decide⟩ using 3; norm_num) (by norm_num)
  have d := h (4*x) (4*x-1) (4*x-2) (4*x-4) (f (3/4)) 6 H0 H1 H2 H4
    (by simpa using hK ⟨3,by decide⟩) (by norm_num)
  have e := h (4*x) (4*x-1) (4*x-2) (4*x-3) (f 1) 24 H0 H1 H2 H3
    (by simpa using hK ⟨4,by decide⟩) (by norm_num)
  have add (x y : ℝ) : |x+y|≤|x|+|y| := abs_add_le _ _
  have sub (x y : ℝ) : |x-y|≤|x|+|y| := by simpa [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
  unfold c4Interpolate
  apply (add _ _).trans
  refine (add_le_add_left ((sub _ _).trans (add_le_add_left ((add _ _).trans
    (add_le_add_left (sub _ _) _)) _)) _).trans ?_
  linarith only [a,b,c,d,e]

theorem actual_C4_noise_uniform_center (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ p : ActualRank (physicalCompleteOffers n)→ℝ,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>decide
        (0≤p r ∧ p r≤(n:ℝ)^(-99/200:ℝ) ∧
         ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n (p r) r|)) ≤
        5*((n:ℝ)^(-1:ℝ)+(n:ℝ)^(-1/100:ℝ)/(ε/2560)^2) := by
  classical
  filter_upwards [eventually_canonical_native_terminal_rank_noise (ε/2560) (by positivity),
    eventually_ge_atTop (1:ℕ)] with n hn hN
  intro p
  let c := (n:ℝ)^(-99/200:ℝ)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hc : 0<c := Real.rpow_pos_of_pos hn0 _
  let F (i : Fin 5) (r : ActualRank (physicalCompleteOffers n)) :=
      (ε/2560)*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n (c*((i.val:ℝ)/4)) r|
  have hIncl (r : ActualRank (physicalCompleteOffers n)) (hp : 0≤p r ∧ p r≤c ∧
      ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n (p r) r|) : ∃ i,F i r := by
    by_contra h
    have hB (i : Fin 5) : |nativeC4OriginalLateNoise n (c*((i.val:ℝ)/4)) r|≤
        (ε/2560)*(n:ℝ)^(3/2:ℝ) := le_of_lt (lt_of_not_ge (fun hh=>h ⟨i,hh⟩))
    have h0 : 0≤p r/c := div_nonneg hp.1 hc.le
    have h1 : p r/c≤1 := (div_le_one hc).mpr hp.2.1
    have H := c4_interp_abs_bound (p r/c) ((ε/2560)*(n:ℝ)^(3/2:ℝ))
      (fun y=>nativeC4OriginalLateNoise n (c*y) r) h0 h1 hB
    rw [←c4_interpolate_nativeLateNoise,show c*(p r/c)=p r by field_simp] at H
    have hq : 0<(n:ℝ)^(3/2:ℝ) := Real.rpow_pos_of_pos hn0 _
    nlinarith only [H,hp.2.2,mul_pos hε hq]
  refine (show prob (actualRankLaw (physicalCompleteOffers n)) _ ≤ prob (actualRankLaw (physicalCompleteOffers n))
    (fun r=>@decide (∃ i,F i r) Fintype.decidableExistsFintype) from ?_).trans
      ((t4_prob_finite_exists _ F).trans ?_)
  · unfold prob
    apply sum_le_sum
    intro r hr
    apply mul_le_mul_of_nonneg_left _ ((actualRankLaw _).weight_nonneg r hr)
    by_cases hh : 0≤p r ∧ p r≤c ∧ ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n (p r) r|
    · simp [bit,hh,hIncl r hh,c] 
    · simp [bit,hh,c]; split <;> norm_num
  · calc
      _ ≤ ∑ _ : Fin 5,((n:ℝ)^(-1:ℝ)+(n:ℝ)^(-1/100:ℝ)/(ε/2560)^2) := by
        apply sum_le_sum
        intro i _
        have hi : (i.val:ℝ)≤4 := by exact_mod_cast (show i.val≤4 by omega)
        have hI : (i.val:ℝ)/4≤1 := by linarith
        exact hn (c*((i.val:ℝ)/4)) (by positivity)
          (by simpa using mul_le_mul_of_nonneg_left hI hc.le)
      _ = _ := by simp [nsmul_eq_mul]; ring

#print axioms c4_interpolate_nativeLateNoise
#print axioms actual_C4_noise_uniform_center
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
