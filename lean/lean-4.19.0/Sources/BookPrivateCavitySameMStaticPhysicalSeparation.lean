module

public import BookPrivateCavitySameMStaticPhysicalRatio
public import BookPrivateCavitySameMStaticRootSeparation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter JSP960.CodegreeMomentAssembly
open scoped Topology BigOperators

variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

noncomputable def c4StaticWindowBad (A : V→V→Bool) : Bool :=
  decide (¬(0<physicalC4BridgeScale A ∧
    |physicalFullColor A-2*physicalC4BridgeScale A| < physicalC4BridgeScale A/8))

noncomputable def c4BiasWindowBad (A : V→V→Bool) : Bool :=
  decide (¬(0<physicalC4BridgeScale A ∧
    |physicalC4BridgeBias A| < physicalC4BridgeScale A/8))

theorem radius_quarter_of_color_and_bias (A : V→V→Bool)
    (hA : c4StaticWindowBad A=false) (hB : c4BiasWindowBad A=false) :
    |physicalCenteredC4Ratio A-2|<1/4 := by
  have ha : 0<physicalC4BridgeScale A ∧
      |physicalFullColor A-2*physicalC4BridgeScale A|<physicalC4BridgeScale A/8 := by
    simpa [c4StaticWindowBad] using hA
  have hb : |physicalC4BridgeBias A|<physicalC4BridgeScale A/8 := by
    have hb' : 0<physicalC4BridgeScale A ∧
        |physicalC4BridgeBias A|<physicalC4BridgeScale A/8 := by
      simpa [c4BiasWindowBad] using hB
    exact hb'.2
  apply (physical_C4_two_error A ha.1).trans_lt
  apply (div_lt_iff₀ ha.1).mpr
  linarith [ha.2,hb]

theorem overlap_C4_bad_le_color_bias (P Q : OutcomeLaw X) (A : X→V→V→Bool) :
    overlapProb P Q (fun x=> !(within (X:=fun _ : ℕ=>X) (n:=0)
      (fun x=>physicalCenteredC4Ratio (A x)) 2 (1/4) x)) ≤
      overlapProb P Q (fun x=>c4StaticWindowBad (A x))+
        prob P (fun x=>c4BiasWindowBad (A x)) := by
  unfold overlapProb
  rw [prob_eq_fullWeight]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hm : 0≤min (fullWeight P x) (fullWeight Q x) :=
    le_min (fullWeight_nonneg _ _) (fullWeight_nonneg _ _)
  have hM := min_le_left (fullWeight P x) (fullWeight Q x)
  let w := within (X:=fun _ : ℕ=>X) (n:=0) (fun z=>physicalCenteredC4Ratio (A z)) 2 (1/4) x
  change min (fullWeight P x) (fullWeight Q x)*bit (!w) ≤
    min (fullWeight P x) (fullWeight Q x)*bit (c4StaticWindowBad (A x))+
    fullWeight P x*bit (c4BiasWindowBad (A x))
  cases h₁ : c4StaticWindowBad (A x) <;> cases h₂ : c4BiasWindowBad (A x)
  · have h := radius_quarter_of_color_and_bias (A x) h₁ h₂
    have hw : w=true := decide_eq_true h
    simp [hw,h₁,h₂,bit]
  · cases hw : w <;> simp [hw,h₁,h₂,bit,fullWeight_nonneg]
  · cases hw : w <;> simp [hw,h₁,h₂,bit,hm]
  · cases hw : w
    · simp only [h₁,h₂,hw,Bool.not_false,bit,if_true,mul_one]
      linarith [fullWeight_nonneg P x]
    · simp [h₁,h₂,hw,bit]
      exact add_nonneg hm (fullWeight_nonneg P x)

/-- Physical same-edge-count separation criterion, with the true 8/3 centre and
the static colour prediction 2. The graph statistic is the actual centred C4. -/
theorem static_physical_sameM_separation
    {X V : ℕ→Type*} [∀ n,Fintype (X n)] [∀ n,DecidableEq (X n)]
    [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)]
    (P Q : ∀ n,OutcomeLaw (X n)) (A : ∀ n,X n→V n→V n→Bool)
    (hTrue : Tendsto (fun n=>prob (P n) (within (fun x=>physicalCenteredC4Ratio (A n x))
      (8/3) (1/4))) atTop (𝓝 1))
    (hColor : Tendsto (fun n=>overlapProb (P n) (Q n) (fun x=>c4StaticWindowBad (A n x))) atTop (𝓝 0))
    (hBias : Tendsto (fun n=>prob (P n) (fun x=>c4BiasWindowBad (A n x))) atTop (𝓝 0)) :
    Tendsto (fun n=>finiteTV (P n) (Q n)) atTop (𝓝 1) := by
  apply tendsto_TV_one_of_separated_centers P Q (fun n x=>physicalCenteredC4Ratio (A n x))
    (8/3) 2 (1/4) (by norm_num [abs_of_nonneg]) hTrue
  have h := hColor.add hBias
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n=>overlap_nonneg _ _ _
  · exact Eventually.of_forall fun n=>overlap_C4_bad_le_color_bias (P n) (Q n) (A n)

end JSP960.BookPrivateCavity.SameM
