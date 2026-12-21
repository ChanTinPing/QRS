module

public import BookPrivateCavityIntegerWheel
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival JSP960.RemovalTerminalLaw
open Filter Real Asymptotics
open JSP960.BookSingleSurvival.AnnealFixed
open scoped BigOperators Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_sharedIntegerCut_guarded_wheel_prefix
    {a q : ℝ} (ha : 0<a) (haε : a ≤ 2*(1/10000000000:ℝ)) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (T : Finset Offer) (good : ℕ → Graph → Prop) (s : TrackingState), s.index=0 →
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let δ := x^(-a)
      let R : ℕ := 2^(33+1)-3
      ∀ ρ : ℝ,
      (∀ (z : TrackingState), good z.index z.graph → z.index < H →
        z.graph.Nodup ∧ wheelCutMass m₀ z.index = (z.graph.toFinset.card:ℝ) ∧
        (∀ e ∈ z.graph.toFinset,e.1 ≠ e.2) ∧
        (∀ t, Eligible z.graph t → t ∈ T) ∧
        (∀ e ∈ z.graph.toFinset,
          |((edgeHitChoices (liveProposals T z.graph) e).card:ℝ)-wheelCutDensity N m₀ z.index|
            ≤ δ*wheelCutDensity N m₀ z.index)) →
      trackingHit T ∅ (fun z => H ≤ z.index) (fun z => ¬good z.index z.graph) H s ≤ ρ →
      1-ρ-x^(-q) ≤ guardedQueryMass T ∅
        (fun i g => good i g ∧ wheelGuard N H R m₀ (x^(-a/4)) i g) (fun _ => 1) H s.index s.graph := by
  let R : ℕ := 2^(33+1)-3
  have hBase := eventually_integerCut_guarded_wheel_prefix R ha haε (by norm_num)
    (show 0≤q+2 by linarith)
  filter_upwards [hBase,eventually_ge_atTop (R+1)] with N hBaseN hN
  intro T good s hsi
  dsimp only
  intro ρ hstate hprob
  have h := hBaseN T good s hsi ρ hstate hprob
  refine le_trans ?_ h
  let x : ℝ := N
  have hxR : ((R+1:ℕ):ℝ)≤x := by
    change ((R+1:ℕ):ℝ)≤(N:ℝ)
    exact_mod_cast hN
  have hx : 0<x := by
    have h1 : 0<((R+1:ℕ):ℝ) := by positivity
    exact h1.trans_le hxR
  have hp : x*((R+1:ℕ):ℝ)*x^(-(q+2)) ≤ x^(-q) := calc
    _ ≤ x*x*x^(-(q+2)) := by gcongr
    _ = x^(-q) := by
      rw [← pow_two, ← Real.rpow_natCast, ← Real.rpow_add hx]
      congr 1
      push_cast
      ring
  change 1-ρ-x^(-q)≤1-ρ-x*((R+1:ℕ):ℝ)*x^(-(q+2))
  linarith only [hp]

end JSP960.BookPrivateCavity

