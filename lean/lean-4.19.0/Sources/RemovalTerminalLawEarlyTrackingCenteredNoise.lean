module

public import RemovalTerminalLawEarlyTrackingCenteredExtension
public import RemovalTerminalLawEarlyTrackingCriticalMoments
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable def extensionLoss {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (g : Graph) (u : Offer) : ℝ :=
  ((liveRootedExtensions R S g).card:ℝ)-((liveRootedExtensions R S (removeOffer g u)).card:ℝ)

noncomputable def extensionCenteredIncrement {I J : Type*}
    (R : Finset I) (S : I→Finset Edge) (R₀ : Finset J) (S₀ : J→Finset Edge)
    (g : Graph) (u : Offer) (q qp : ℝ) : ℝ :=
  (((liveRootedExtensions R S (removeOffer g u)).card:ℝ)-
      qp*((liveRootedExtensions R₀ S₀ (removeOffer g u)).card:ℝ))-
    (((liveRootedExtensions R S g).card:ℝ)-q*((liveRootedExtensions R₀ S₀ g).card:ℝ))

theorem extensionCenteredIncrement_decomp {I J : Type*}
    (R : Finset I) (S : I→Finset Edge) (R₀ : Finset J) (S₀ : J→Finset Edge)
    (g : Graph) (u : Offer) (q qp : ℝ) :
    extensionCenteredIncrement R S R₀ S₀ g u q qp=
      -extensionLoss R S g u+qp*extensionLoss R₀ S₀ g u+
        (q-qp)*((liveRootedExtensions R₀ S₀ g).card:ℝ) := by
  unfold extensionCenteredIncrement extensionLoss
  ring

theorem extensionLoss_le_three_cap {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (g : Graph) (hnd : g.Nodup) (u : Offer) (K : ℝ) (hK : 0≤K)
    (hcap : ∀ e∈offerEdges u, (rootedIncidence R S g e:ℝ)≤K) :
    0≤extensionLoss R S g u ∧ extensionLoss R S g u≤3*K := by
  have h := rootedExtension_jump_bound R S g hnd u
  change 0≤extensionLoss R S g u ∧ extensionLoss R S g u^2≤_ at h
  have H : (∑ e ∈ offerEdges u, (rootedIncidence R S g e:ℝ)^2) ≤ 3*K^2 := by
    calc
      _ ≤ ∑ _e ∈ offerEdges u, K^2 := Finset.sum_le_sum fun e he =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hcap e he) 2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,card_offerEdges]; norm_num
  refine ⟨h.1,?_⟩
  have hs : extensionLoss R S g u^2 ≤ (3*K)^2 := by linarith only [H,h.2]
  exact (sq_le_sq₀ h.1 (by positivity)).mp hs

/-- Actual oriented jump cap, including both resources read in the same
accepted triangle and the deterministic reference-scale shift. -/
theorem extensionCentered_jump_cap {I J : Type*}
    (R : Finset I) (S : I→Finset Edge) (R₀ : Finset J) (S₀ : J→Finset Edge)
    (g : Graph) (hnd : g.Nodup) (u : Offer) (q qp K L : ℝ)
    (hK : 0≤K) (hL : 0≤L)
    (hcap : ∀ e∈offerEdges u, (rootedIncidence R S g e:ℝ)≤K)
    (hcap₀ : ∀ e∈offerEdges u, (rootedIncidence R₀ S₀ g e:ℝ)≤L) :
    |extensionCenteredIncrement R S R₀ S₀ g u q qp| ≤
      3*K+3 * |qp| * L + |q-qp| * (liveRootedExtensions R₀ S₀ g).card := by
  have h := extensionLoss_le_three_cap R S g hnd u K hK hcap
  have h₀ := extensionLoss_le_three_cap R₀ S₀ g hnd u L hL hcap₀
  rw [extensionCenteredIncrement_decomp]
  refine (abs_add_le _ _).trans ?_
  have hp := (abs_add_le (-extensionLoss R S g u) (qp*extensionLoss R₀ S₀ g u))
  rw [abs_neg,abs_mul,abs_of_nonneg h.1,abs_of_nonneg h₀.1] at hp
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (liveRootedExtensions R₀ S₀ g).card)]
  have hf := mul_le_mul_of_nonneg_left h₀.2 (abs_nonneg qp)
  nlinarith only [hp,h.2,hf]

/-- True second-moment bound for the same-step centered difference.
No cancellation between draws on different root variables was assumed. -/
theorem extensionCentered_secondMoment {I J : Type*}
    (R : Finset I) (S : I→Finset Edge) (R₀ : Finset J) (S₀ : J→Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup)
    (hne : (liveProposals T g).Nonempty) (q qp : ℝ) :
    let A := liveProposals T g;
    let Q := (A.card:ℝ);
    let B := ((liveRootedExtensions R₀ S₀ g).card:ℝ);
    let M := ∑ e ∈ g.toFinset, ((trackingWedges T g e).card:ℝ)*(rootedIncidence R S g e:ℝ)^2;
    let M₀ := ∑ e ∈ g.toFinset, ((trackingWedges T g e).card:ℝ)*(rootedIncidence R₀ S₀ g e:ℝ)^2;
    (∑ u ∈ A, (extensionCenteredIncrement R S R₀ S₀ g u q qp)^2)/Q ≤
      (9*M+9*qp^2*M₀)/Q+3*((q-qp)*B)^2 := by
  let A := liveProposals T g
  let Q := (A.card:ℝ)
  let B := ((liveRootedExtensions R₀ S₀ g).card:ℝ)
  let C := (q-qp)*B
  let X := extensionLoss R S g
  let Y := extensionLoss R₀ S₀ g
  let M := ∑ e ∈ g.toFinset, ((trackingWedges T g e).card:ℝ)*(rootedIncidence R S g e:ℝ)^2
  let M₀ := ∑ e ∈ g.toFinset, ((trackingWedges T g e).card:ℝ)*(rootedIncidence R₀ S₀ g e:ℝ)^2
  have hQ : 0 < Q := by
    change (0:ℝ)<((liveProposals T g).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hne
  have hstep (u : Offer) :
      (extensionCenteredIncrement R S R₀ S₀ g u q qp)^2 ≤
      3*(X u)^2+(3*qp^2)*(Y u)^2+3*C^2 := by
    rw [extensionCenteredIncrement_decomp]
    change (-X u+qp*Y u+C)^2 ≤ _
    nlinarith only [sq_nonneg (-X u-qp*Y u),sq_nonneg (-X u-C),sq_nonneg (qp*Y u-C)]
  change (∑ u ∈ A, (extensionCenteredIncrement R S R₀ S₀ g u q qp)^2)/Q≤
      (9*M+9*qp^2*M₀)/Q+3*C^2
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hstep u) hQ.le).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,add_div,add_div,mul_div_assoc,mul_div_assoc,add_div]
  have hx := rootedExtension_secondMoment R S T g hnd
  have hy := rootedExtension_secondMoment R₀ S₀ T g hnd
  change (∑ u ∈ A, (X u)^2)/Q≤3*M/Q at hx
  change (∑ u ∈ A, (Y u)^2)/Q≤3*M₀/Q at hy
  have he : (A.card:ℝ)*(3*C^2)/Q=3*C^2 := mul_div_cancel_left₀ _ hQ.ne'
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hy (show 0≤3*qp^2 by positivity)
  have hx3 := mul_le_mul_of_nonneg_left hx (show 0 ≤ (3:ℝ) by norm_num)
  rw [show 3*(3*M/Q)=9*M/Q by ring] at hx3
  rw [show 3*qp^2*(3*M₀/Q)=9*qp^2*M₀/Q by ring] at hh
  linarith only [hx3,hh]

end JSP960.RemovalTerminalLaw
