module

public import SATDotRayPayment
public import SATDotRaySchur
public import SATDotRaySlitRead
@[expose] public section

noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open Finset
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def old (a : Ix) := gramOldMoment prior (a.1+2+a.2)
def value (ν : ChannelLaw) (a : Ix) := mixed ν (a.1+2) a.2
def y (ν : ChannelLaw) (a : Ix) := Flux.response ν a.1 a.2
def debit (ν : ChannelLaw) (a : Ix) := loss rayR (value ν a) (old a) / rad a
def rentD (ν : ChannelLaw) (a : Ix) := y ν a ^ 2 / rad a * diagonal a
def coreD (ν : ChannelLaw) (a : Ix) := scaleEta * rentD ν a - debit ν a
def slitS (ν : ChannelLaw) (a : Ix) := Flux.short (Flux.response ν) a.1 a.2 ^ 2 / rad a
def slitT (ν : ChannelLaw) (a : Ix) := Flux.long (Flux.response ν) a.1 a.2 ^ 2 / rad a

def shortE (ν : ChannelLaw) (k : ℕ) := Flux.energy k k (Flux.short (Flux.response ν))
def longE (ν : ChannelLaw) (k : ℕ) := Flux.energy k k (Flux.long (Flux.response ν))
def box := range 96 ×ˢ range 26
def costI (ν : ChannelLaw) := ∑ a ∈ box, coreD ν a

variable {ν : ChannelLaw}

theorem one_sided (hc : Calibrated prior ν) (hκ : 0.74 ≤ physicalKappa rate ν)
    (hM : mixed ν 2 0 ≤ 0.393) (h : tests (∑ i, PackBill.hpack i)) (a : Ix) :
    coreD ν a + scaleEta * (0.114 * slitS ν a + 0.097 * slitT ν a) ≤
      if kept a then coreD ν a else 0 := by
  rcases a with ⟨s,t⟩
  have hp := rad_pos (s,t)
  by_cases ha : kept (s,t)
  · have h₁ := ha.1
    have h₂ := ha.2
    change s < 96 at h₁
    change t < 26 at h₂
    simp [ha,slitS,slitT,Flux.short,Flux.long,not_le.mpr h₁,not_le.mpr h₂]
  rw [ite_eq_right ha]
  have hb := pay hc hκ hM h ha
  change scaleEta * (diagonal (s,t) + (extra s t:ℝ)/1000) * (y ν (s,t))^2 ≤
      loss rayR (value ν (s,t)) (old (s,t)) at hb
  have hh := div_le_div_of_nonneg_right hb hp.le
  have hx : coreD ν (s,t) + scaleEta * ((extra s t:ℝ)/1000 * (y ν (s,t)^2 / rad (s,t))) ≤ 0 := by
    unfold coreD debit rentD
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  by_cases ht : t < 26
  · have hs : 96 ≤ s := by by_contra! hn;exact ha ⟨hn,ht⟩
    rw [show (extra s t:ℝ)/1000 = 0.114 by norm_num [extra,ht]] at hx
    simpa [slitS,slitT,Flux.short,Flux.long,ht,hs,not_le.mpr ht,y] using hx
  · have h₀ := Nat.le_of_not_gt ht
    rw [show (extra s t:ℝ)/1000 = 0.097 by norm_num [extra,ht]] at hx
    simpa [slitS,slitT,Flux.short,Flux.long,ht,h₀,y] using hx

theorem finite_payment (hc : Calibrated prior ν) (hκ : 0.74 ≤ physicalKappa rate ν)
    (hM : mixed ν 2 0 ≤ 0.393) (h : tests (∑ i, PackBill.hpack i)) {k : ℕ} (hk : 96 ≤ k) :
    scaleEta * (∑ a ∈ grid k, rentD ν a) - (∑ a ∈ grid k, debit ν a) +
      scaleEta * (0.114 * shortE ν k + 0.097 * longE ν k) ≤ costI ν := by
  have hh := sum_le_sum (s:=grid k) (fun a _ => one_sided hc hκ hM h a)
  rw [restrict hk (coreD ν),sum_add_distrib,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
  have hs : (∑ a ∈ grid k, slitS ν a) = shortE ν k := by rw [grid,sum_product];rfl
  have ht : (∑ a ∈ grid k, slitT ν a) = longE ν k := by rw [grid,sum_product];rfl
  rw [hs,ht] at hh
  unfold costI box
  simp only [coreD,sum_sub_distrib,←mul_sum] at hh ⊢
  exact hh

def rentK (ν : ChannelLaw) (k : ℕ) := ∑ a ∈ grid k, ∑ b ∈ grid k, rent (y ν) a b
def rentI (ν : ChannelLaw) := ∑ a ∈ box, ∑ b ∈ box, rent (y ν) a b
def totalLoss (ν : ChannelLaw) (k : ℕ) := ∑ a ∈ grid k, debit ν a

theorem positive (hc : Calibrated prior ν) (hκ : 0.74 ≤ physicalKappa rate ν)
    (hM : mixed ν 2 0 ≤ 0.393) (h : tests (∑ i, PackBill.hpack i)) {k : ℕ} (hk : 96 ≤ k) :
    scaleEta * (rentK ν k + 0.114 * shortE ν k + 0.097 * longE ν k) - totalLoss ν k ≤
      scaleEta * rentI ν + costI ν := by
  have h₁ : rentK ν k ≤ rentI ν + ∑ a ∈ grid k, rentD ν a := crop (y ν) hk
  have h₂ := finite_payment hc hκ hM h hk
  have h₃ : 0 ≤ scaleEta := by unfold scaleEta; positivity
  unfold totalLoss
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ h₃]

#print axioms positive
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur

