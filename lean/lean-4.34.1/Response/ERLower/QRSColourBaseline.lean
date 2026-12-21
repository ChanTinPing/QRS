module

public import Response.ERLower.QRSColourDegree
public import Response.ERLower.AvailableSecond
@[expose] public section

/-! Symmetric hard-colour priors are preserved by the actual cavity
decoder, including mixed old priors. A fixed missing-colour event pays
the likelihood floor used in the Poisson domination. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Channel
noncomputable section
namespace Response.ERLower.QRSColour

variable {k : ℕ}

theorem colour_permutation_E (ps : List (Letter k)) (e : Equiv.Perm (Fin k))
    (hs : ∀ p ∈ ps, ∀ a,(p : Letter k).p (e a)=p.p a) (f : State k → ℝ) :
    E ps (fun M => f (M.map e.toEmbedding)) = E ps f := by
  induction ps generalizing f with
  | nil => simp [E]
  | cons p ps ih =>
    have h (M : State k) :
        Channel.step p (fun T => f (T.map e.toEmbedding)) M =
        Channel.step p f (M.map e.toEmbedding) := by
      unfold Channel.step
      congr 1
      rw [← Equiv.sum_comp e (fun a => p.p a*f ((M.map e.toEmbedding).erase a))]
      simp_rw [hs p List.mem_cons_self, Finset.map_erase]
      rfl
    rw [E,funext h,ih (fun p hp => hs p (List.mem_cons_of_mem _ hp)),E]

theorem colour_prior_symmetric (ps : List (Letter k))
    (h : ∀ p ∈ ps, ∀ a b,(p : Letter k).p a=p.p b) (a b : Fin k) :
    normalizedLetter ps (some a)=normalizedLetter ps (some b) := by
  let e := Equiv.swap a b
  have hE := colour_permutation_E ps e (fun p hp i => h p hp _ _) (readLetter (some (e a)))
  have htest (M : State k) : readLetter (some (e a)) (M.map e.toEmbedding)=readLetter (some a) M := by
    have hh : M.map e.toEmbedding={e a} ↔ M={a} := by
      rw [← show ({a}:State k).map e.toEmbedding={e a} by simp]
      exact (Finset.map_injective e.toEmbedding).eq_iff
    simp [readLetter,exactOne,hh]
  simp_rw [htest] at hE
  unfold normalizedLetter rawLetter
  rw [hE,show e a=b by simp [e]]

theorem fixed_colour_floor (r : ℝ) (hr : 0≤r) (ps : List (Letter k)) (a : Fin k)
    (h : ∀ p ∈ ps,(1-p.p a)≥r) : r^ps.length≤Channel.Z ps := by
  have H : r^ps.length ≤ Channel.A ps a := by
    induction ps with
    | nil => simp [Channel.A,E]
    | cons p ps ih =>
      rw [hit_append,List.length_cons,pow_succ']
      exact mul_le_mul (h p List.mem_cons_self) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
        (pow_nonneg hr _) (hr.trans (h p List.mem_cons_self))
  apply H.trans
  apply Channel.mono
  intro M
  by_cases ha : a∈M
  · have hM : M.card≠0 := ne_of_gt (card_pos.mpr ⟨a,ha⟩)
    simp [ha,live,hM]
  · simp only [ha,ite_false,live]
    split <;> norm_num

theorem entropy_abs_quadratic {x : ℝ} (h : 0≤x) :
    |entropyMass x|≤1+x^2 := by
  by_cases hz : x=0
  · simp [hz,entropyMass]
  have hp : 0<x := lt_of_le_of_ne h (Ne.symm hz)
  by_cases hx : 1≤x
  · unfold entropyMass
    rw [abs_of_nonneg (mul_nonneg h (log_nonneg hx))]
    have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) h
    nlinarith
  · have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hp)) h
    rw [log_inv,mul_sub,mul_inv_cancel₀ hz,mul_one] at H
    have hn : entropyMass x≤0 := mul_nonpos_of_nonneg_of_nonpos h (log_nonpos hp.le (le_of_not_ge hx))
    rw [abs_of_nonpos hn]
    unfold entropyMass at *
    nlinarith [sq_nonneg x]

theorem degreeRead_exp_envelope {I : Type} (p p₀ : I → Letter k) {r : ℝ}
    (hr : 0<r) (h1 : r≤1) (a : Fin k) (hbase : ∀ i, r≤1-(p₀ i).p a)
    (n : ℕ) (x : Fin n → I) : |degreeRead p p₀ x|≤2*((r⁻¹)^2)^n := by
  have hLo : r^n≤Channel.Z (oldWord p₀ x) := by
    have h := fixed_colour_floor r hr.le (oldWord p₀ x) a
      (fun t ht => by
        obtain ⟨i,hi⟩ := List.mem_ofFn.mp ht
        exact hi ▸ hbase (x i))
    simpa only [oldWord,List.length_ofFn] using h
  have hzp : 0<Channel.Z (oldWord p₀ x) := (pow_pos hr n).trans_le hLo
  have hL : Channel.Z (oldWord p x)/Channel.Z (oldWord p₀ x)≤(r⁻¹)^n := by
    rw [inv_pow]
    refine (div_le_div_of_nonneg_right (channel_z_mem _).2 hzp.le).trans ?_
    rw [one_div]
    exact inv_anti₀ (pow_pos hr n) hLo
  have h0 : 0≤Channel.Z (oldWord p x)/Channel.Z (oldWord p₀ x) :=
    div_nonneg (channel_z_mem _).1 hzp.le
  unfold degreeRead
  apply (entropy_abs_quadratic h0).trans
  rw [← pow_mul,pow_mul']
  have hs := pow_le_pow_left₀ h0 hL 2
  have hm : 1≤((r⁻¹)^n)^2 := one_le_pow₀ (one_le_pow₀ ((one_le_inv₀ hr).mpr h1))
  linarith

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.colour_prior_symmetric
#print axioms Response.ERLower.QRSColour.degreeRead_exp_envelope