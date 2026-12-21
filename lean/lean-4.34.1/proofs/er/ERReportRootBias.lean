module

public import ERReportCutJoint
public import Response.ERLower.GoodSector
@[expose] public section

/-! Remove a true global selection bias *before* replacing the conditioned
physical match within each prefix. No bad prefix is treated as if the
rare matching had positive conditional mass there. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {Z X : Type} [Fintype Z] [Fintype X]
  (q : Probe.Law Z) (K : Z → Probe.Law X) (E : Z → X → Prop)

def rootRate (z : Z) := prob (K z) (keep (E z))
def rootedGiven (z : Z) : Probe.Law X := after (K z) (keep (E z))
def originalRooted : Probe.Law (Z × X) :=
  after (disintegration q K) (keep (fun x => E x.1 x.2))

theorem rootRate_exact :
    prob (disintegration q K) (keep (fun x => E x.1 x.2)) = avg q (rootRate K E) :=
  avg_disintegration q K (fun z x => (keep (E z)).bit x)

theorem originalRooted_avg (F : Z × X → ℝ) (h : 0 < avg q (rootRate K E)) :
    avg (originalRooted q K E) F =
      avg q (fun z => rootRate K E z * avg (rootedGiven K E z) (fun x => F (z,x))) /
        avg q (rootRate K E) := by
  apply (eq_div_iff h.ne').mpr
  rw [mul_comm,← rootRate_exact q K E]
  unfold originalRooted
  rw [bayes]
  have e : (avg (disintegration q K) fun w => (keep fun x => E x.1 x.2).bit w * F w) =
      avg q (fun z => avg (K z) (fun x => (keep (E z)).bit x * F (z,x))) := by
    refine Eq.trans ?_ (avg_disintegration q K _)
    apply congrArg (avg (disintegration q K))
    funext z
    cases z
    rfl
  rw [e]
  apply congrArg (avg q)
  funext z
  exact (bayes (K z) (keep (E z)) (fun x => F (z,x))).symm

/-- Rooting the whole joint experiment biases the outer prefix by its
actual nomination probability. If this differs from a constant at the
given L1 scale, dropping the outer tilt costs the stated joint L1,
with no local inverse probability in the numerator. -/
theorem rooted_joint_bias {c : ℝ} (h : 0 < avg q (rootRate K E)) :
    posteriorL1 (originalRooted q K E) (disintegration q (rootedGiven K E)) ≤
        2 * avg q (fun z => |rootRate K E z - c|) / avg q (rootRate K E) := by
  apply l1_of_bounded_tests
  intro F hF
  rw [originalRooted_avg q K E F h,
    avg_disintegration q (rootedGiven K E) (fun z x => F (z,x))]
  have hb (z : Z) : |avg (rootedGiven K E z) (fun x => F (z,x))| ≤ 1 :=
    (abs_avg _ _).trans ((Probe.mono _ (fun x => hF (z,x))).trans_eq (avg_const _ 1))
  simpa only [mul_one] using normalizedTilt_bound q (rootRate K E)
    (fun z => avg (rootedGiven K E z) (fun x => F (z,x))) c 1 h hb

/-- Actual named hole followed by the conditional outward test. The
outward payment belongs inside the named-hole conditional experiment. -/
theorem rootRate_two_visible (K : Probe.Law X) (H O : X → Prop) :
    prob K (keep (fun x => H x ∧ O x)) =
      prob K (keep H) * prob (after K (keep H)) (keep O) := by
  rw [show prob (after K (keep H)) (keep O) =
      avg (after K (keep H)) (keep O).bit from rfl,bayes]
  apply congrArg (avg K)
  funext x
  by_cases hx : H x <;> by_cases hy : O x <;> simp [keep,hx,hy]

/-- With a good prefix, pay a relative named-hole error and the
outward failure *conditional on the hole*. On bad prefixes pay the
full exceptional stock probability. This compares the whole joint
after global conditioning to sampling the original prefix first and
conditioning within each row. -/
theorem rooted_joint_named_outward (H O : Z → X → Prop) (good : Z → Prop)
    {c ε τ : ℝ} (hc : c ∈ Set.Ioc (0:ℝ) 1) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hroot : ∀ z, good z → |prob (K z) (keep (H z)) - c| ≤ c*ε)
    (hout : ∀ z, good z →
      1 - prob (after (K z) (keep (H z))) (keep (O z)) ≤ τ)
    (hsmall : c*(ε+(1+ε)*τ) + avg q (fun z => if good z then 0 else 1) ≤ c/2) :
    let E := fun z x => H z x ∧ O z x
    posteriorL1 (originalRooted q K E) (disintegration q (rootedGiven K E)) ≤
      4 * (ε+(1+ε)*τ + avg q (fun z => if good z then 0 else 1)/c) := by
  let E := fun z x => H z x ∧ O z x
  let η := ε+(1+ε)*τ
  let D := avg q (fun z => if good z then (0:ℝ) else 1)
  have hη : 0 ≤ η := by unfold η; positivity
  have rate (z : Z) : rootRate K E z ∈ Set.Icc (0:ℝ) 1 := Pins.mem _ _
  have goodRate (z : Z) (hz : good z) : |rootRate K E z - c| ≤ c*η := by
    let u := prob (K z) (keep (H z))
    let v := prob (after (K z) (keep (H z))) (keep (O z))
    have hu : 0 ≤ u := (Pins.mem _ _).1
    have hv : v ≤ 1 := (Pins.mem _ _).2
    have hr : rootRate K E z = u*v := rootRate_two_visible (K z) (H z) (O z)
    have h₁ : |u-c| ≤ c*ε := hroot z hz
    have h₂ : |v-1| ≤ τ := by rw [abs_of_nonpos (sub_nonpos.mpr hv),neg_sub]; exact hout z hz
    have maxU : u ≤ c*(1+ε) := by have := (abs_le.mp h₁).2; nlinarith
    rw [hr]
    refine (abs_sub_le _ u _).trans ?_
    rw [show u*v-u = u*(v-1) by ring,abs_mul,abs_of_nonneg hu]
    have g := (mul_le_mul_of_nonneg_left h₂ hu).trans (mul_le_mul_of_nonneg_right maxU hτ)
    unfold η
    nlinarith only [g,h₁]
  have actualBias : avg q (fun z => |rootRate K E z - c|) ≤ c*η+D :=
    likelihoodAbs_le q (rootRate K E) good ⟨hc.1.le,hc.2⟩ hη rate goodRate
  have hm : c/2 ≤ avg q (rootRate K E) := by
    have h := abs_avg_sub q (rootRate K E) (fun _ => c)
    rw [avg_const] at h
    have hi := (abs_le.mp (h.trans (actualBias.trans hsmall))).1
    linarith
  have hm' : 0 < avg q (rootRate K E) := (half_pos hc.1).trans_le hm
  refine (rooted_joint_bias q K E (c := c) hm').trans ?_
  have htot : 0 ≤ c*η+D := (Probe.nonneg _ fun _ => abs_nonneg _).trans actualBias
  calc
    _ ≤ 2*(c*η+D) / avg q (rootRate K E) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left actualBias (by norm_num)) hm'.le
    _ ≤ 2*(c*η+D)/(c/2) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) htot) (half_pos hc.1) hm
    _ = _ := by
      field_simp [hc.1.ne']
      ring

/-- Drop a previously applied latent guard *after* fixing the same
conditional physical kernel on each prefix (with explicit fallback).
No division by the rare query rate remains in this step. -/
theorem drop_guard_after_root (G : Z → Prop) (L : Z → Probe.Law X) :
    posteriorL1 (disintegration (after q (keep G)) L) (disintegration q L) ≤
      2 * bad q G := by
  apply l1_of_bounded_tests
  intro F hF
  rw [avg_disintegration _ _ (fun z x => F (z,x)),avg_disintegration _ _ (fun z x => F (z,x))]
  let f (z : Z) := avg (L z) (fun x => F (z,x))
  let p := prob q (keep G)
  let q₁ := after q (keep G)
  let q₂ := after q (flip (keep G))
  have hb (M : Probe.Law Z) : |avg M f| ≤ 1 := by
    apply (abs_avg _ _).trans
    apply (Probe.mono M (g := fun _ => 1) _).trans_eq (avg_const _ _)
    intro z
    exact (abs_avg _ _).trans ((Probe.mono _ (fun x => hF (z,x))).trans_eq (avg_const _ _))
  have split : avg q f = p * avg q₁ f + (1-p) * avg q₂ f := by
    unfold p q₁ q₂
    rw [← opposite,bayes,bayes,← Probe.add]
    apply congrArg (avg q)
    funext z
    unfold Pins.flip
    ring
  change |avg q₁ f - avg q f| ≤ 2*(1-p)
  rw [split,show avg q₁ f - (p*avg q₁ f+(1-p)*avg q₂ f) =
    (1-p)*(avg q₁ f - avg q₂ f) by ring]
  have h : 0 ≤ 1-p := sub_nonneg.mpr (Pins.mem _ _).2
  rw [abs_mul,abs_of_nonneg h,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hb q₁,hb q₂])) h

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.rooted_joint_bias
#print axioms Response.ERLower.ReportFixed.rootRate_two_visible

#print axioms Response.ERLower.ReportFixed.rooted_joint_named_outward

#print axioms Response.ERLower.ReportFixed.drop_guard_after_root
