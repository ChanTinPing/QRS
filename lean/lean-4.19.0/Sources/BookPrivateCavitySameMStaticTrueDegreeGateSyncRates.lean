module

public import BookPrivateCavitySameMStaticTrueDegreeGateSyncDerivatives
public import BookPrivateCavityLinearDepth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open MeasureTheory Filter Set
open scoped Topology Classical
noncomputable section

theorem degree_gate_sync_derivative_steps_geometric (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (hsize : s.roster.card≤s.graph.length)
    (e : Edge) (he : e∈s.graph) (m : Offer→Bool) (t : Offer) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ d : ℕ in atTop, ∀ a∈Icc (0:ℝ) 1,
      |degreeGateSyncSlope s T e m t (d+2) a-degreeGateSyncSlope s T e m t (d+1) a| ≤ C*(1/2:ℝ)^d ∧
      |degreeGateSyncCurv s T e m t (d+2) a-degreeGateSyncCurv s T e m t (d+1) a| ≤ C*(1/2:ℝ)^d := by
  let B := (1+2*T.card:ℝ)
  let G := (s.graph.length+1:ℝ)
  let C := 8*G^2*B^4*(T.card:ℝ)
  let ρ := (3*(T.card:ℝ))*B^2
  refine ⟨C,by dsimp [C,G,B]; positivity,?_⟩
  have hCast : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hCast.eventually_ge_atTop (2*Real.exp 1*ρ)] with d hD
  intro a ha
  let k := (degreeGateSameType (degreeGateLayers T s (d+2)) t).card
  let R := degreeGateTail (T.card:ℝ) (3*(T.card:ℝ)) d
  have hN : (k:ℝ)≤G*B^(d+2) := by
    have h0 := degree_gate_layers_roster_growth T s hsize (d+2)
    have hSk : k≤(degreeGateLayers T s (d+2)).roster.card := card_filter_le _ _
    have hK := hSk.trans (h0.1.trans h0.2)
    have hK' : (k:ℝ)≤(s.graph.length:ℝ)*B^(d+2) := by dsimp [B]; exact_mod_cast hK
    exact hK'.trans (mul_le_mul_of_nonneg_right (by dsimp [G]; linarith) (by dsimp [B]; positivity))
  have hR : 0≤R := degree_gate_tail_nonnegative _ _ (by positivity) (by positivity) d
  have hGB : 1≤G*B^(d+2) := by
    have hG : 1≤G := by dsimp [G]; linarith only [Nat.cast_nonneg (α:=ℝ) s.graph.length]
    have hB : 1≤B := by dsimp [B]; linarith only [Nat.cast_nonneg (α:=ℝ) T.card]
    exact one_le_mul_of_one_le_of_one_le hG (one_le_pow₀ hB)
  have hK : (k.choose 2:ℝ)≤(k:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow k 2
  have hS : (k:ℝ)*2≤8*(G*B^(d+2))^2 := by
    have h := mul_nonneg (show 0≤G*B^(d+2) by positivity) (show 0≤G*B^(d+2)-1 by linarith)
    nlinarith only [h,hN,show 0≤G*B^(d+2) by positivity]
  have hQ : (k.choose 2:ℝ)*8≤8*(G*B^(d+2))^2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) hN 2
    linarith only [hK,h]
  have hGeo := factorial_linear_tail ρ d (by dsimp [ρ,B]; positivity) hD
  have hC : (8*(G*B^(d+2))^2)*R ≤ C*(1/2:ℝ)^d := by
    have hEq : (8*(G*B^(d+2))^2)*R = C*(ρ^d/((d+1).factorial:ℝ)) := by
      have hp : (B^(d+2))^2=(B^2)^d*B^4 := by
        rw [←pow_mul,show (d+2)*2=2*d+4 by omega,pow_add,pow_mul]
      rw [mul_pow,hp]
      simp only [R,C,ρ,degreeGateTail,mul_pow]
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hGeo (by dsimp [C,G,B]; positivity)
  obtain ⟨h1,h2⟩ := degree_gate_sync_derivatives_approx μ s T hs e he m t
    (d:=d) (j:=d+2) (by omega) a ha.1 ha.2
  refine ⟨h1.trans ?_,h2.trans ?_⟩
  · exact (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hS hR : (k:ℝ)*(2*R)≤_).trans hC
  · exact (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hQ hR : (k.choose 2:ℝ)*(8*R)≤_).trans hC
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
