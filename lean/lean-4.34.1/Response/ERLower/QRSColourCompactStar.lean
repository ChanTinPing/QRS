module

public import Response.ERLower.QRSColourSelectorMark
public import Response.ERLower.QRSColourCompactStrict
@[expose] public section

open scoped Classical BigOperators
open MeasureTheory Real Finset Response.ER Response.ER.Channel
noncomputable section
namespace Response.ERLower.QRSColour

variable {T : Type} [TopologicalSpace T] {k : ℕ}

structure ColourFamily (T : Type) [TopologicalSpace T] (k : ℕ) where
  P : Fin k → C(T,ℝ)
  nn : ∀ a x,0≤P a x
  sub : ∀ x,∑ a,P a x≤1

def ColourFamily.letter (P : ColourFamily T k) (x : T) : Letter k :=
  ⟨fun a => P.P a x,fun a => P.nn a x,P.sub x⟩

def symmetricFamily (hk : 2≤k) (u : C(T,UnitInterval)) : ColourFamily T k where
  P _ := scaledPrior (1/k) u
  nn _ x := (scaled_prior_mem _ (by positivity) u x).1
  sub x := by
    have hK : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have hp := (scaled_prior_mem (1/(k:ℝ)) (by positivity) u x).2
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have H := mul_le_mul_of_nonneg_left hp hK.le
    rwa [mul_one_div_cancel hK.ne'] at H

theorem continuous_channel_word {n : ℕ} (p : Fin n → T → Letter k)
    (hp : ∀ i a,Continuous (fun x => (p i x).p a))
    (f : T → State k → ℝ) (hf : ∀ s,Continuous (fun x => f x s)) :
    Continuous (fun x => E (List.ofFn (fun i => p i x)) (f x)) := by
  induction n generalizing f with
  | zero => simpa only [List.ofFn_zero,E] using hf univ
  | succ n ih =>
    simp only [List.ofFn_succ,E]
    have h (s : State k) : Continuous (fun x => Channel.step (p 0 x) (f x) s) := by
      unfold Channel.step
      exact ((continuous_const.sub (continuous_finsetSum _ (fun a _=>hp 0 a))).mul (hf s)).add
        (continuous_finsetSum _ (fun a _ => (hp 0 a).mul (hf (s.erase a))))
    exact ih (fun i => p i.succ) (fun i => hp i.succ) _ h

theorem continuous_family_wordZ (P : ColourFamily T k) (n : ℕ) :
    Continuous (fun x : Fin n → T => Channel.Z (List.ofFn fun i => P.letter (x i))) := by
  unfold Channel.Z
  exact continuous_channel_word (fun i (x : Fin n→T) => P.letter (x i))
    (fun i a => (P.P a).continuous.comp (continuous_apply i)) (fun _ s => live s) (fun _ => continuous_const)

theorem symmetric_half_floor (hk : 2≤k) (u : C(T,UnitInterval)) (a : Fin k) (x : T) :
    (1/2:ℝ)≤1-((symmetricFamily hk u).letter x).p a := by
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  have hp := (scaled_prior_mem (1/(k:ℝ)) (by positivity) u x).2
  have h : (1:ℝ)/(k:ℝ)≤1/2 := (div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith)
  change (1/2:ℝ)≤1-scaledPrior (1/k) u x
  linarith

theorem continuous_family_prior_positive (hk : 2≤k) (u : C(T,UnitInterval))
    {n : ℕ} (x : Fin n → T) :
    0<Channel.Z (List.ofFn fun i => (symmetricFamily hk u).letter (x i)) := by
  let a : Fin k := ⟨0,by omega⟩
  have h := fixed_colour_floor (1/2) (by norm_num)
    (List.ofFn fun i => (symmetricFamily hk u).letter (x i)) a
    (fun p hp => by
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
      exact hi ▸ symmetric_half_floor hk u a (x i))
  exact (pow_pos (by norm_num) _).trans_le h

def compactStarRead (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval)) (n : ℕ) :
    C(Fin n → T,ℝ) where
  toFun x := entropyMass (Channel.Z (List.ofFn fun i => P.letter (x i))/
    Channel.Z (List.ofFn fun i => (symmetricFamily hk u).letter (x i)))
  continuous_toFun := Real.continuous_mul_log.comp
    ((continuous_family_wordZ P n).div (continuous_family_wordZ (symmetricFamily hk u) n)
      (fun x => (continuous_family_prior_positive hk u x).ne'))

theorem compact_star_envelope [CompactSpace T] (hk : 2≤k) (P : ColourFamily T k)
    (u : C(T,UnitInterval)) (n : ℕ) :
    ‖compactStarRead hk P u n‖≤2*(4:ℝ)^n := by
  apply ((compactStarRead hk P u n).norm_le (by positivity)).mpr
  intro x
  let a : Fin k := ⟨0,by omega⟩
  have h := degreeRead_exp_envelope P.letter (symmetricFamily hk u).letter (r:=1/2)
    (by norm_num) (by norm_num) a (symmetric_half_floor hk u a) n x
  change ‖entropyMass (Channel.Z (List.ofFn fun i => P.letter (x i))/
    Channel.Z (List.ofFn fun i => (symmetricFamily hk u).letter (x i)))‖ ≤ _
  norm_num [degreeRead,oldWord,Real.norm_eq_abs] at h ⊢
  exact h

variable [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]

theorem actual_compact_star_poisson_derivative (hk : 2≤k)
    (P : ColourFamily T k) (u : C(T,UnitInterval)) (μ ν : ProbabilityMeasure T) {d : ℝ} (hd : 0≤d) :
    HasDerivWithinAt (continuousSelectorPoisson d μ ν (compactStarRead hk P u))
      (∑' n,poissonMass d n*
        markedResponse (continuousCondRead μ ν (compactStarRead hk P u n)) selectorOrigin selectorVelocity)
      (Set.Icc (0:ℝ) 1) 0 :=
  compact_selector_poisson_derivative μ ν (compactStarRead hk P u) hd
    (by norm_num) (by norm_num) (compact_star_envelope hk P u)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_compact_star_poisson_derivative