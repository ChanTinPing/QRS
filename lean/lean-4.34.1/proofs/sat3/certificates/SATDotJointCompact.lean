module

public import SATDotJointDefects
public import Mathlib.Data.Nat.Factorial.Basic
@[expose] public section

/-! Exact finite outward charge for the retained 96×26 Gram rectangle.
Integer beta uses the positive factorial expression, with the original
coordinate convention: s=0 means posterior exponent two. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Finset MeasureTheory
open Response.ER (Law)
open Response.SAT
set_option maxHeartbeats 220000
set_option maxRecDepth 12000

theorem halfCoeff_factorial (n : ℕ) :
    halfCoeff n = ((2*n).factorial:ℝ)/(4^n*(n.factorial:ℝ)^2) := by
  induction n with
  | zero => norm_num [halfCoeff]
  | succ n ih =>
    have h₁ : ((n+1).factorial:ℝ) = ((n:ℝ)+1)*(n.factorial:ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h₂ : ((2*(n+1)).factorial:ℝ) =
        (2*(n:ℝ)+2)*(2*(n:ℝ)+1)*((2*n).factorial:ℝ) := by
      rw [show 2*(n+1)=(2*n+1)+1 by omega]
      simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      ring
    rw [halfCoeff,ih,h₁,h₂,pow_succ]
    have hp : 0 < (n:ℝ)+1 := by positivity
    have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    field_simp [hp.ne', hf.ne']
    ring

theorem postCoeff_div (s : ℕ) :
    postCoeff s = halfCoeff (s+1)/(2*((s:ℝ)+2)) := by
  have hh : halfCoeff (s+2) = halfCoeff (s+1) *
      ((2 * ((s+1:ℕ):ℝ)+1)/(2*(((s+1:ℕ):ℝ)+1))) := rfl
  unfold postCoeff
  rw [hh]
  push_cast
  have he : (s:ℝ)+1+1=(s:ℝ)+2 := by ring
  rw [he]
  have hp : 0 < (s:ℝ)+2 := by positivity
  field_simp [hp.ne']
  ring

def betaNumerator (s t : ℕ) : ℕ := 10^18*((2*(s+1)).factorial)*((2*t).factorial)
def betaDenominator (s t : ℕ) : ℕ :=
  4^(s+1+t)*((s+1).factorial)^2*(t.factorial)^2*(2*(s+2))
def betaUnits (s t : ℕ) : ℕ := betaNumerator s t / betaDenominator s t
def roundedBeta (s t : ℕ) : ℝ := (betaUnits s t:ℝ)/10^18

theorem betaDenominator_pos (s t : ℕ) : 0<betaDenominator s t := by
  unfold betaDenominator
  have hf := Nat.factorial_pos (s+1)
  have hg := Nat.factorial_pos t
  positivity

theorem betaRatio (s t : ℕ) :
    (betaNumerator s t:ℝ)/(betaDenominator s t:ℝ) = 10^18*jointCoeff s t := by
  rw [jointCoeff,postCoeff_div,halfCoeff_factorial (s+1),halfCoeff_factorial t]
  unfold betaNumerator betaDenominator
  push_cast
  rw [pow_add]
  have hp : 0 < (s:ℝ)+2 := by positivity
  have hf : 0 < ((s+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (s+1)
  have hg : 0 < (t.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos t
  field_simp [hp.ne',hf.ne',hg.ne']
  ring

theorem roundedBeta_sound (s t : ℕ) : 0≤roundedBeta s t ∧ roundedBeta s t≤jointCoeff s t := by
  refine ⟨by unfold roundedBeta; positivity,?_⟩
  have hD : (0:ℝ)<betaDenominator s t := by exact_mod_cast betaDenominator_pos s t
  have H : (betaUnits s t:ℝ)*(betaDenominator s t:ℝ)≤(betaNumerator s t:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (betaNumerator s t) (betaDenominator s t)
  have hh := (le_div_iff₀ hD).mpr H
  rw [betaRatio] at hh
  exact (div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using hh)

def roundedBaseline (oldUnits : ℕ→ℕ) : ℕ :=
  ∑ s ∈ range 96, ∑ t ∈ range 26,betaUnits s t * (oldUnits (s+2+t))^2

theorem roundedBaseline_cast (oldUnits : ℕ→ℕ) :
    (∑ s∈range 96, ∑ t∈range 26,roundedBeta s t*((oldUnits (s+2+t):ℝ)/10^10)^2)
      = (roundedBaseline oldUnits:ℝ)/10^38 := by
  unfold roundedBaseline
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro s _
  rw [sum_div]
  apply sum_congr rfl
  intro t _
  unfold roundedBeta
  norm_num
  ring

attribute [local irreducible] roundedBaseline roundedBeta jointDefect

theorem actual_joint_compact {ρ : Law} {ν : ChannelLaw} {d : ℝ} (hr : Regular ρ)
    (hc : Calibrated ρ ν) (hd : 0<d) (hd' : 2*d≤12.80036)
    (hκ : 0.74≤physicalKappa d ν) (hV : priorHalf ρ≤0.1272821)
    (oldUnits : ℕ→ℕ) (hOld : ∀ k, (oldUnits k:ℝ)/10^10≤gramOldMoment ρ k)
    (hBase : 2194760756427220428647584580629658046≤roundedBaseline oldUnits) :
    (∑ s∈range 96, ∑ t∈range 26,roundedBeta s t * jointDefect ρ ν s t)≤0.047524 := by
  have hβ (s : ℕ) (_ : s ∈ range 96) (t : ℕ) (_ : t ∈ range 26) :
      0≤roundedBeta s t ∧ roundedBeta s t≤jointCoeff s t := roundedBeta_sound s t
  have hL (k : ℕ) : 0≤(oldUnits k:ℝ)/10^10 ∧ (oldUnits k:ℝ)/10^10≤gramOldMoment ρ k :=
    ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), hOld k⟩
  have h := joint_rounded_defect hr hc 96 26 roundedBeta
    (fun k => (oldUnits k:ℝ)/10^10) hβ hL
  rw [roundedBaseline_cast] at h
  have hBnat : ((2194760756427220428647584580629658046:ℕ):ℝ) ≤
      (roundedBaseline oldUnits:ℝ) := Nat.cast_le.mpr hBase
  have hB : (2194760756427220428647584580629658046:ℝ) ≤
      (roundedBaseline oldUnits:ℝ) := by simpa only [Nat.cast_ofNat] using hBnat
  have hK := (div_le_iff₀ (by positivity : 0<2*d)).2
    (by simpa only [actual_kappa_identity hr hc,mul_comm (2*d)] using hκ :
      0.74≤(priorHalf ρ-gramDiagonal ν)*(2*d))
  have hK' : 0.74/12.80036≤0.74/(2*d) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hd'
  exact h.trans (by linarith only [hB,hK,hK',hV])

#print axioms halfCoeff_factorial
#print axioms roundedBeta_sound
#print axioms actual_joint_compact
end Response.SATSign.DotMoment
