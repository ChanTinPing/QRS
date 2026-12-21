module

public import SATDotRayIdentity
public import SATDotRayTerminal
@[expose] public section
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open Finset Filter Topology
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem split_energy (ν : ChannelLaw) {k : ℕ} (hk : 96 ≤ k) :
    Flux.energy k k (Flux.response ν) = E ν + shortE ν k + longE ν k := by
  rw [E_eq,show box = range 96 ×ˢ range 26 by rfl,←restrict hk (fun a => y ν a ^2 / rad a)]
  simp only [grid,sum_product,shortE,longE,Flux.energy,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [kept,y,rad,Flux.short,Flux.long]
  by_cases hj : j < 26
  · have h' : ¬26 ≤ j := by omega
    by_cases hi : i < 96
    · have h'' : ¬96 ≤ i := by omega
      simp [hi,h',h'',hj]
    · have h'' : 96 ≤ i := by omega
      simp [hi,h',h'',hj]
  · have h' : 26 ≤ j := by omega
    simp [hj,h']

def approx (ν : ChannelLaw) (k : ℕ) :=
  scaleEta * (rentK ν k + Flux.readFull k k (Flux.response ν) (Flux.gainRow ν) +
    0.0002 * Flux.energy k k (Flux.response ν) + 2 * 0.0000152^2 / 0.0002) - totalLoss ν k

def finiteScore (ν : ChannelLaw) :=
  score (envelope Arms.w Arms.u Arms.v toll) (fun _ => 0) rayWeight rayOld rayR rayErr (rayX ν)

theorem capped_from_rows {ν : ChannelLaw} (hc : Calibrated prior ν) (hκ : 0.74 ≤ physicalKappa rate ν)
    (hM : mixed ν 2 0 ≤ 0.393) (h : tests (∑ i, PackBill.hpack i)) :
    ∀ᶠ k in atTop, approx ν k ≤ finiteScore ν - 1/10^15 := by
  obtain ⟨S,T,hs,ht,es,et,hs',ht'⟩ := bothLimits hc
  have h₁ : ∀ᶠ k in atTop, S^2 - 1/10^7 < shortE ν k :=
    hs'.eventually (lt_mem_nhds (by linarith only))
  have h₂ : ∀ᶠ k in atTop, T^2 - 1/10^7 < longE ν k :=
    ht'.eventually (lt_mem_nhds (by linarith only))
  have h₃ := paid_tails S T (Real.sqrt (E ν))
  rw [Real.sq_sqrt (show 0 ≤ E ν from Flux.energy_nonneg _ _ _)] at h₃
  filter_upwards [h₁,h₂,Flux.actual_negative hc hs ht es et,eventually_ge_atTop 96]
    with k hk₁ hk₂ hn hk
  have hp := positive hc hκ hM h hk
  rw [approx,split_energy ν hk,finiteScore,finite_identity hc]
  unfold N scaleEta rayErr
  unfold scaleEta at hp
  linarith only [hp,hn,h₃,hk₁,hk₂,es k,et k]

theorem capped_limit {ν : ChannelLaw} (hc : Calibrated prior ν) (hκ : 0.74 ≤ physicalKappa rate ν)
    (hM : mixed ν 2 0 ≤ 0.393) (h : tests (∑ i, PackBill.hpack i))
    {x : ℝ} (hx : Tendsto (approx ν) atTop (𝓝 x)) : x ≤ finiteScore ν - 1/10^15 :=
  le_of_tendsto hx (capped_from_rows hc hκ hM h)

#print axioms capped_limit
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
