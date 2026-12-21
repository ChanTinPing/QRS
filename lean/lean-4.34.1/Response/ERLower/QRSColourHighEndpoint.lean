module

public import Response.ERLower.QRSColourHighRates
@[expose] public section

/-! The actual high-information finite channel test closes at both
fixed-degree and Poisson stars. A physical fixed-law hypothesis is
explicit; no mixed-information profile is ruled out by this module. -/
open scoped Classical BigOperators
open Real Finset Response.ER Response.ER.Channel Response.ER.Probe
noncomputable section
namespace Response.ERLower.QRSColour

variable {k : ℕ} {X : Type} [Fintype X]

theorem actual_high_exterior (hk : 256≤k) (μ : Probe.Law X) (P : X → Letter k)
    (u : X → ℝ) (hU : ∀ x,u x≤1/k)
    (hMean : ∀ a,avg μ (fun x => (P x).p a)=avg μ u)
    (hWild : avg μ (fun x => 1-(k:ℝ)*u x)≤1/((k:ℝ)-1))
    (hHigh : ∀ a, (9999/10000:ℝ)≤(k:ℝ)*avg μ (fun x => ((P x).p a)^2)) :
    ∀ a b, a≠b → avg μ (fun x => highOutside (P x) a b)≤highR k := by
  have hk0 : 0<k := by omega
  have hk' : (0:ℝ)<k := by exact_mod_cast hk0
  have hk2 : (256:ℝ)≤k := by exact_mod_cast hk
  have hU' : avg μ u≤1/k := by
    simpa using (Probe.mono μ hU)
  have h₀ : (1/((k:ℝ)-1))≤1/255 := by
    simp only [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hUM : (254/255:ℝ)/k≤avg μ u := by
    rw [avg_sub,avg_const,Probe.scale] at hWild
    apply (div_le_iff₀ hk').mpr
    linarith [hWild.trans h₀]
  intro a b hab
  apply high_outside_average hk0 μ P hab
  · intro c; rw [hMean]; exact hUM
  · intro c
    have h (x : X) : (P x).p c*(1-(P x).p c)=(P x).p c-((P x).p c)^2 := by ring
    simp_rw [h,avg_sub,hMean]
    have hH : (9999/10000:ℝ)/k≤avg μ (fun x => ((P x).p c)^2) :=
      (div_le_iff₀ hk').mpr (by simpa only [mul_comm] using hHigh c)
    refine (sub_le_sub hU' hH).trans_eq ?_
    ring

theorem hard_bits_are_one_letter (p : Letter k) (hp : ∀ a,p.p a=0 ∨ p.p a=1) :
    ∃ a, p=revealedLetter a := by
  have heq (q : Letter k) (h : ∀ a,p.p a=q.p a) : p=q := by
    obtain ⟨f,hf,hs⟩ := p
    obtain ⟨g,hg,ht⟩ := q
    obtain rfl : f=g := funext h
    rfl
  by_cases H : ∃ a, p.p a=1
  · obtain ⟨a,ha⟩ := H
    refine ⟨some a,heq _ (fun b=> ?_)⟩
    by_cases h : b=a
    · subst b
      simp [revealedLetter,ha]
    · have hb : p.p b=0 := by
        have e := distinct_colour_mass_nonneg p h
        linarith [p.nn b,ha]
      simp [revealedLetter,Ne.symm h,hb]
  · refine ⟨none,heq _ (fun b => ?_)⟩
    have hz := (hp b).resolve_right (fun hh => H ⟨b,hh⟩)
    simpa [revealedLetter] using hz

theorem er_high_physical_fixed (hk : 256≤k) (hL : 100≤log (k:ℝ))
    {d : ℝ} (hd : 0≤d) (hdlo : (19/10:ℝ)*(k:ℝ)*log (k:ℝ)≤d)
    (hdhi : d≤3*(k:ℝ)*log (k:ℝ))
    (μ : Probe.Law X) (P Q : X → Letter k) (u : X → ℝ)
    (hu : ∀ x a,(Q x).p a=u x) (hU : ∀ x,u x≤1/k)
    (hMean : ∀ a,avg μ (fun x => (P x).p a)=avg μ u)
    (hWild : avg μ (fun x => 1-(k:ℝ)*u x)≤1/((k:ℝ)-1))
    (hHigh : ∀ a, (9999/10000:ℝ)≤(k:ℝ)*avg μ (fun x => ((P x).p a)^2))
    (hFixed : avg μ (fun x => highSignal (P x))=∑' n,poissonMass d n*degreeHigh n μ P Q) :
    ∀ x, 0<μ.w x → ∃ a,P x=revealedLetter a := by
  intro x hx
  apply hard_bits_are_one_letter
  apply high_fix_pure μ P (highPoissonFactor_lt_one hk hL hd hdlo hdhi) _ x hx
  have hr0 : 0≤highR k := by
    have h : (256:ℝ)≤k := by exact_mod_cast hk
    unfold highR
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith))
  exact hFixed.le.trans (poisson_high_contraction (by omega) d hd μ P Q u hu hU hr0
      (actual_high_exterior hk μ P u hU hMean hWild hHigh))

theorem regular_high_physical_fixed (hk : 256≤k) (hL : 100≤log (k:ℝ))
    (n : ℕ) (hdlo : (19/10:ℝ)*(k:ℝ)*log (k:ℝ)≤n)
    (hdhi : (n:ℝ)+1≤3*(k:ℝ)*log (k:ℝ))
    (μ : Probe.Law X) (P Q : X → Letter k) (u : X → ℝ)
    (hu : ∀ x a,(Q x).p a=u x) (hU : ∀ x,u x≤1/k)
    (hMean : ∀ a,avg μ (fun x => (P x).p a)=avg μ u)
    (hWild : avg μ (fun x => 1-(k:ℝ)*u x)≤1/((k:ℝ)-1))
    (hHigh : ∀ a, (9999/10000:ℝ)≤(k:ℝ)*avg μ (fun x => ((P x).p a)^2))
    (hFixed : avg μ (fun x => highSignal (P x))=degreeHigh (n+1) μ P Q) :
    ∀ x, 0<μ.w x → ∃ a,P x=revealedLetter a := by
  intro x hx
  apply hard_bits_are_one_letter
  apply high_fix_pure μ P (highDegreeFactor_lt_one hk hL hdlo hdhi) _ x hx
  have hr0 : 0≤highR k := by
    have h : (256:ℝ)≤k := by exact_mod_cast hk
    unfold highR
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith))
  exact hFixed.le.trans (competing_rate (by omega) n μ P Q u hu hU hr0
    (actual_high_exterior hk μ P u hU hMean hWild hHigh))

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.er_high_physical_fixed
#print axioms Response.ERLower.QRSColour.regular_high_physical_fixed