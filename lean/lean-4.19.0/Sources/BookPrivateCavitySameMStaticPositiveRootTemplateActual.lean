module

public import BookPrivateCavitySameMStaticPositiveRootTemplateMoments
public import BookPrivateCavitySameMStaticPositiveT4Asym
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.SpreadFromGuard
open scoped BigOperators Topology Classical
noncomputable section
variable {L : Type*} [Fintype L] [DecidableEq L]

theorem t4_guarded_rooted_template_actual_cut {a : ℝ} (ha : 0<a)
    (R : Finset L) (E : Finset (L×L)) (rank : L→ℕ) (hRank : ∀ e∈E,rank e.1<rank e.2)
    (q σ : ℝ) (hσ : 0<σ) :
    ∀ᶠ n : ℕ in atTop, ∀ (ρ : L→Fin n) (c : ℝ),0<c →
      (∀ D⊆univ \ R,c≤(n:ℝ)^D.card*(t4CutP n)^(exposedTestEdges E R D).card) →
      guardedHostMean (physicalCompleteOffers n) (t4ActualGood n a)
        (fun H=>if (n:ℝ)^σ*(((n:ℝ)^(univ \ R).card*(t4CutP n)^E.card)/c) ≤
          t4RootedTemplateCount R ρ E H then 1 else 0)
        (lowerCommonSteps n) 0 (physicalCompleteGraph n)≤(n:ℝ)^(-q) := by
  classical
  obtain ⟨k,hK⟩ := exists_nat_gt ((q+1)/(σ/2))
  have hK' : q+1<(σ/2)*(k:ℝ) := by
    have d := (div_lt_iff₀ (half_pos hσ)).mp hK
    linarith only [d]
  let t := k*E.card
  let s (n : ℕ) := t+6*t4Depth 0 n+1
  let S (n : ℕ) := uniformSpreadMultiplier (s n) (lowerCommonSteps n)
    ((n:ℝ)^(2*sharedCutEta)) ((n:ℝ)^(-a)) (lowerCommonM₀ n)
  have hS := t4_cut_spread_limit ha 0 (by norm_num) t
  have hF := eventual_const_rpow_absorption (c:=t4RootedAttachmentFactor R k) (a:=0) (b:=σ/2) (half_pos hσ)
  filter_upwards [hS.1,hS.2.eventually (Iio_mem_nhds (show (1:ℝ)<2 by norm_num)), hF,
    eventually_ge_atTop (12:ℕ)] with n hLoss hS2 hF hn
  intro ρ c hc hMin
  let p := t4CutP n
  let H := lowerCommonSteps n
  let m₀ := lowerCommonM₀ n
  let m := m₀-3*(H:ℝ)
  let δ := (n:ℝ)^(-a)
  let Y := (n:ℝ)^(2*sharedCutEta)
  let J := ((n:ℝ)^(univ \ R).card*p^E.card)/c
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let good := t4ActualGood n a
  let b := (n:ℝ)^σ*J
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn2 : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have hCorr := wheel_integerCut_corridor hn (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) H le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hCorr
  have hm : 0<m := (div_pos (Real.rpow_pos_of_pos hn0 _) (by norm_num) : (0:ℝ)<(n:ℝ)^(3/2+sharedCutEta)/4).trans_le hCorr.1
  have hp0 : 0<p := div_pos hm (hm.trans_le hCorr.2.1)
  have hp1 : p≤1 := (div_le_one (hm.trans_le hCorr.2.1)).mpr hCorr.2.1
  have hY : 0<Y := Real.rpow_pos_of_pos hn0 _
  have hδ0 : 0≤δ := Real.rpow_nonneg hn0.le _
  have hJ : 0<J := by unfold J; positivity
  have hb : 0<b := mul_pos (Real.rpow_pos_of_pos hn0 _) hJ
  have hs0 : 0≤S n := Real.exp_nonneg _
  have hS' : S n≤2 := hS2.le
  have hSpread := uniform_spread_from_tracking T good g (s n) H m₀ Y δ hm hY hδ0 hLoss
    (fun i Z hZ=>t4_actual_good_rows n hn a i Z hZ)
  have hB := t4_guarded_rooted_unbalanced_tail (show 0<n by omega) R ρ E rank hRank
    T good H g k p c (S n) b hp0 hp1 hc hs0 hb hMin
    (fun W hw=>hSpread W (by dsimp [s,t]; omega))
  have hBrace : t4RootedAttachmentFactor R k*J/b≤(n:ℝ)^(-σ/2) := by
    have hF' : t4RootedAttachmentFactor R k≤(n:ℝ)^(σ/2) := by
      simpa only [Real.rpow_zero,mul_one] using hF
    apply (div_le_iff₀ hb).mpr
    calc
      _ ≤ (n:ℝ)^(σ/2)*J := mul_le_mul_of_nonneg_right hF' hJ.le
      _ = (n:ℝ)^(-σ/2)*b := by
        unfold b
        rw [←mul_assoc,←Real.rpow_add hn0]
        congr 2
        ring
  have hB0 : 0≤t4RootedAttachmentFactor R k*J/b := by unfold t4RootedAttachmentFactor; positivity
  have hR : ((n:ℝ)^(-σ/2))^k≤(n:ℝ)^(-q-1) := by
    rw [←Real.rpow_natCast ((n:ℝ)^(-σ/2)),←Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hK'])
  refine hB.trans ?_
  calc
    _ ≤ 2*((n:ℝ)^(-σ/2))^k := mul_le_mul hS' (pow_le_pow_left₀ hB0 hBrace _) (pow_nonneg hB0 _) (by norm_num)
    _ ≤ 2*(n:ℝ)^(-q-1) := mul_le_mul_of_nonneg_left hR (by norm_num)
    _ ≤ (n:ℝ)*(n:ℝ)^(-q-1) := mul_le_mul_of_nonneg_right hn2 (Real.rpow_nonneg hn0.le _)
    _ = _ := by
      nth_rw 1 [←Real.rpow_one (n:ℝ)]
      rw [←Real.rpow_add hn0,show 1+(-q-1)= -q by ring]
end
end JSP960.BookPrivateCavity.SameM
