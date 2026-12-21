module

public import BookPrivateCavitySameMStaticPositiveRootTemplateMin
public import BookPrivateCavitySameMStaticPositiveRootTemplateRank
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
set_option maxHeartbeats 400000
noncomputable section

def t4RootedFiniteChart (L : Type*) [Fintype L] [DecidableEq L] [LinearOrder L] :=
  {z : Finset L × Finset (L×L) // ∀ e ∈ z.2,e.1<e.2}

instance {L : Type*} [Fintype L] [DecidableEq L] [LinearOrder L] :
    Fintype (t4RootedFiniteChart L) :=
  inferInstanceAs (Fintype {z : Finset L × Finset (L×L) // ∀ e ∈ z.2,e.1<e.2})

def t4RootedChartBad {L : Type*} [Fintype L] [DecidableEq L] [LinearOrder L]
    (σ : ℝ) (n : ℕ) (G : Graph) (z : t4RootedFiniteChart L) : Prop :=
  ∃ ρ : L→Fin n,
    (n:ℝ)^σ*(((n:ℝ)^(univ \ z.1.1).card*(t4CutP n)^z.1.2.card)/
      t4RootedMin n (t4CutP n) z.1.1 z.1.2) ≤
      t4RootedTemplateCount z.1.1 ρ z.1.2 G

theorem t4_prob_classical_chart_sum {I X : Type*} [Fintype I]
    {n : ℕ} (hn : 0<(n:ℝ)) (hN : Fintype.card I≤n)
    (D : OutcomeLaw X) (u : I→X→Prop) (q : ℝ)
    (hU : ∀ i, prob D (fun x=>t4ClassicalBit (u i x))≤(n:ℝ)^(-(q+1))) :
    prob D (fun x=>t4ClassicalBit (∃ i,u i x))≤(n:ℝ)^(-q) := by
  classical
  let P (x : X) := t4ClassicalBit (∃ i,u i x)
  let Q (i : I) (x : X) := t4ClassicalBit (u i x)
  have hC (x : X) (hx : P x=true) : ∃ i,Q i x=true := by
    obtain ⟨i,hi⟩ := (t4ClassicalBit_iff _).mp hx
    exact ⟨i,(t4ClassicalBit_iff _).mpr hi⟩
  calc
    prob D P ≤ ∑ i,prob D (Q i) := t4_prob_finite_cover D P Q hC
    _ ≤ ∑ _i : I,(n:ℝ)^(-(q+1)) := sum_le_sum (fun i _=>hU i)
    _ = (Fintype.card I:ℝ)*(n:ℝ)^(-(q+1)) := by simp only [sum_const,nsmul_eq_mul,card_univ]
    _ ≤ (n:ℝ)*(n:ℝ)^(-(q+1)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hN) (Real.rpow_nonneg hn.le _)
    _ = (n:ℝ)^(-q) := by
      nth_rw 1 [←Real.rpow_one (n:ℝ)]
      rw [←Real.rpow_add hn]
      congr 1
      ring

attribute [local irreducible] actualRankLaw physicalCompleteOffers physicalCompleteGraph
  t4ActualPrefixTrace t4ActualPrefixHost t4ActualGood t4RootedChartBad

theorem t4_rooted_chart_uniform {L : Type*} [Fintype L] [DecidableEq L] [LinearOrder L]
    (rank : L→ℕ) (hRank : StrictMono rank) {a : ℝ} (ha : 0<a)
    (q σ : ℝ) (hσ : 0<σ) :
    ∀ᶠ n : ℕ in atTop, 0<t4CutP n →
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>t4ClassicalBit
        (∃ z : t4RootedFiniteChart L,
          traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
          t4RootedChartBad σ n (t4ActualPrefixHost n r) z))≤(n:ℝ)^(-q) := by
  classical
  let P (z : t4RootedFiniteChart L) (n : ℕ) :=
    ∀ c : ℝ, 0<c →
      (∀ D⊆univ \ z.1.1,c≤(n:ℝ)^D.card*(t4CutP n)^(exposedTestEdges z.1.2 z.1.1 D).card) →
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>t4ClassicalBit
        (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
        ∃ ρ : L→Fin n, (n:ℝ)^σ*(((n:ℝ)^(univ \ z.1.1).card*(t4CutP n)^z.1.2.card)/c) ≤
          t4RootedTemplateCount z.1.1 ρ z.1.2 (t4ActualPrefixHost n r)))≤(n:ℝ)^(-(q+1))
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ z, P z n := by
    rw [Filter.eventually_all]
    intro z
    exact t4_actual_rooted_template_uniform ha z.1.1 z.1.2 rank
      (fun e he=>hRank (z.2 e he)) (q+1) σ hσ
  filter_upwards [hAll,eventually_ge_atTop (max 1 (Fintype.card (t4RootedFiniteChart L)))] with n hn hN
  intro hp
  have hn0 : 0<n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
  let D := actualRankLaw (physicalCompleteOffers n)
  let u (z : t4RootedFiniteChart L) (r : ActualRank (physicalCompleteOffers n)) :=
    traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
    t4RootedChartBad σ n (t4ActualPrefixHost n r) z
  have hU (z : t4RootedFiniteChart L) : prob D
      (fun r=>t4ClassicalBit (u z r))≤(n:ℝ)^(-(q+1)) := by
    unfold u t4RootedChartBad
    exact hn z _ (t4RootedMin_pos hn0 hp _ _)
      (fun A hA=>t4RootedMin_le n _ _ _ A hA)
  exact t4_prob_classical_chart_sum (I:=t4RootedFiniteChart L)
    (by exact_mod_cast hn0) ((le_max_right _ _).trans hN) D u q hU

open IntegerCut
theorem t4_rooted_chart_true_cut {L : Type*} [Fintype L] [DecidableEq L] [LinearOrder L]
    (rank : L→ℕ) (hRank : StrictMono rank) {a : ℝ} (ha : 0<a) (ha' : a<canonicalBFLGamma)
    (q σ : ℝ) (hq : 0≤q) (hσ : 0<σ) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>t4ClassicalBit
        (∃ z : t4RootedFiniteChart L,t4RootedChartBad σ n (t4ActualPrefixHost n r) z)) ≤
        (n:ℝ)^(-q) := by
  filter_upwards [t4_rooted_chart_uniform rank hRank ha (q+1) σ hσ,
    t4_eventually_cut_gate ha ha' (q+1) (by linarith),
    eventually_ge_atTop (12:ℕ)] with n hc hg hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hGeom := integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn
  have hp : 0<t4CutP n := (Real.rpow_pos_of_pos hn0 _).trans_le hGeom.1
  let D := actualRankLaw (physicalCompleteOffers n)
  let A : ActualRank (physicalCompleteOffers n)→Bool := fun r=>!actualRankGate
    (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n) (t4ActualGood n a) r
  let B : ActualRank (physicalCompleteOffers n)→Bool := fun r=>t4ClassicalBit
    (∃ z : t4RootedFiniteChart L,
      traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
      t4RootedChartBad σ n (t4ActualPrefixHost n r) z)
  have hA : prob D A ≤ 5*(n:ℝ)^(-(q+1)) := by
    unfold A t4ActualGood
    exact hg
  have hB : prob D B ≤ (n:ℝ)^(-(q+1)) := hc hp
  refine (prob_mono_on D _ (fun r => A r || B r) ?_).trans
    ((finite_prob_or_bound D A B).trans ((add_le_add hA hB).trans ?_))
  · intro r _ hz
    obtain ⟨z,hz⟩ := (t4ClassicalBit_iff _).mp hz
    by_cases H : traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r)
    · have hk : B r=true := (t4ClassicalBit_iff _).mpr ⟨z,H,hz⟩
      simp [hk]
    · have hk : actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n)
          (physicalCompleteGraph n) (t4ActualGood n a) r=false := by
        unfold t4ActualPrefixTrace at H
        exact decide_eq_false H
      simp [A,hk]
  · calc
      _ = 6*(n:ℝ)^(-(q+1)) := by ring
      _ ≤ (n:ℝ)*(n:ℝ)^(-(q+1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show 6≤n by omega))
          (Real.rpow_nonneg hn0.le _)
      _ = _ := by
        nth_rw 1 [←Real.rpow_one (n:ℝ)]
        rw [←Real.rpow_add hn0]
        congr 1
        ring


end
end JSP960.BookPrivateCavity.SameM
