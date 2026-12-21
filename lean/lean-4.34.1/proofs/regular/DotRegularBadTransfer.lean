module

public import DotRegularNegative
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

/-! Final projection of degree-two configuration transfer to the real
uniform labelled simple graph. The incoming finite inequality compares
actual bad-simple events of the two pairing laws. -/
open Filter Finset Real SimpleGraph Equiv Response.Regular.PairingLimit
open scoped Topology Classical
noncomputable section
namespace Response.Regular.DotOuter

theorem admissible_add_two (d : ℕ) : admissible (d+2) = admissible d := by
  unfold admissible
  congr 1
  congr 1
  ext n
  change Even ((d+2)*n) ↔ Even (d*n)
  constructor
  · rintro ⟨a,ha⟩
    have he : d*n+2*n = a+a := by rwa [Nat.add_mul] at ha
    exact ⟨a-n,by omega⟩
  · rintro ⟨a,ha⟩
    refine ⟨a+n,?_⟩
    rw [Nat.add_mul,ha]
    omega

theorem cdf_le_one_actual (d k n : ℕ) : cdf d k n ≤ 1 := by
  unfold cdf
  have h := card_filter_le (s:=sample d n) (p:=fun G => G.Colorable k)
  by_cases pos : 0 < (sample d n).card
  · exact (div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast h)
  · have z : (sample d n).card = 0 := by omega
    simp [z]

def actualBadMass {n d : ℕ} (k : ℕ) (τ : socket n d → socket n d) : ℝ :=
  ∑ G : SimpleGraph (Fin n), graphMass τ G * (if G.Colorable k then 0 else 1)

theorem actualBadMass_as_config {n d : ℕ} (k : ℕ) (τ : socket n d → socket n d) :
    actualBadMass k τ =
      (∑ σ : Config d n, if ∃ G, realizes G (mate τ σ) ∧ ¬ G.Colorable k then (1:ℝ) else 0) /
        (Fintype.card (Config d n) : ℝ) := by
  unfold actualBadMass
  simp_rw [graphMass,div_mul_eq_mul_div,sum_mul]
  rw [← sum_div,sum_comm]
  apply congrArg (fun x : ℝ => x / (Fintype.card (Config d n):ℝ))
  apply sum_congr rfl
  intro σ _
  by_cases h : ∃ G, realizes G (mate τ σ) ∧ ¬ G.Colorable k
  · obtain ⟨G,hG,col⟩ := h
    rw [ite_eq_left ⟨G,hG,col⟩,sum_eq_single G]
    · simp [hG,col]
    · intro H _ ne
      have nH : ¬ realizes H (mate τ σ) := fun hH => ne (realizes_injective hH hG)
      simp [nH]
    · simp
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro G _
    by_cases hG : realizes G (mate τ σ)
    · have yes : G.Colorable k := by by_contra no; exact h ⟨G,hG,no⟩
      simp [yes]
    · simp [hG]

theorem actualSimpleMass_le_one {n d : ℕ} (τ : socket n d → socket n d) :
    pairingSimpleMass τ ≤ 1 := by
  unfold pairingSimpleMass
  rw [total_eq]
  calc
    _ ≤ ∑ _ : Config d n, (Fintype.card (Config d n) : ℝ)⁻¹ := by
      apply sum_le_sum
      intro σ _
      unfold simpleWeight
      split
      · exact le_rfl
      · positivity
    _ = 1 := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity)

theorem actualBadMass_eq_tail {n d k : ℕ} {τ : socket n d → socket n d}
    (inv : Function.Involutive τ) (free : ∀ i, τ i ≠ i) (hs : 0 < pairingSimpleMass τ) :
    actualBadMass k τ = pairingSimpleMass τ * (1-cdf d k n) := by
  let good (G : SimpleGraph (Fin n)) : ℝ := if G.Colorable k then 1 else 0
  have geq : (∑ G, graphMass τ G * good G) / pairingSimpleMass τ = cdf d k n := by
    unfold pairingSimpleMass
    rw [graph_conditioned inv free good]
    simp [cdf,good]
  have ge := (div_eq_iff hs.ne').mp geq
  have eq : (∑ G, graphMass τ G * good G) + actualBadMass k τ = pairingSimpleMass τ := by
    unfold actualBadMass pairingSimpleMass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro G _
    by_cases h : G.Colorable k <;> simp [h,good]
  rw [ge] at eq
  linarith only [eq,show pairingSimpleMass τ * (1-cdf d k n) =
    pairingSimpleMass τ - cdf d k n * pairingSimpleMass τ by ring]

theorem bad_mass_transfer_of_planted {lo hi Q c C : ℝ} (hc : 0 < c) (hl : 0 ≤ lo)
    (P : c*lo ≤ Q) (S : Q^2 ≤ C*hi) : lo^2 ≤ (C/c^2)*hi := by
  have hq : 0 ≤ Q := (mul_nonneg hc.le hl).trans P
  have A := ((sq_le_sq₀ (mul_nonneg hc.le hl) hq).2 P).trans S
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hc 2)).mpr
  convert A using 1; ring

theorem cdf_down_two_from_bad_mass {k d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C)
    (transfer : ∀ᶠ n in admissible d,
      actualBadMass k (explicitPairing d n)^2 ≤ C*actualBadMass k (explicitPairing (d+2) n))
    (high : Tendsto (cdf (d+2) k) (admissible (d+2)) (𝓝 1)) :
    Tendsto (cdf d k) (admissible d) (𝓝 1) := by
  let a := exp (-(((d:ℝ)^2-1)/4))/2
  have aPos : 0 < a := by unfold a; positivity
  have aLt : a < exp (-(((d:ℝ)^2-1)/4)) := by
    unfold a
    linarith only [exp_pos (-(((d:ℝ)^2-1)/4))]
  have lo := (explicitPairing_simple_limit hd).eventually (lt_mem_nhds aLt)
  have hp : 0 < d+2 := by omega
  have upper := (explicitPairing_simple_limit hp).eventually (lt_mem_nhds (exp_pos _))
  have upperPair := explicitPairing_good (d+2)
  rw [admissible_add_two] at high upper upperPair
  have lim : Tendsto (fun n => 1-cdf (d+2) k n) (admissible d) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:= (1:ℝ))).sub high
  have R := ((lim.const_mul C).sqrt).div_const a
  simp only [mul_zero,sqrt_zero,zero_div] at R
  have claim : Tendsto (fun n => 1-cdf d k n) (admissible d) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds R
    · exact Eventually.of_forall (fun n => sub_nonneg.mpr (cdf_le_one_actual d k n))
    · filter_upwards [transfer,lo,upper,explicitPairing_good d,upperPair] with n H L U dP eP
      change a < pairingSimpleMass (explicitPairing d n) at L
      change 0 < pairingSimpleMass (explicitPairing (d+2) n) at U
      rw [actualBadMass_eq_tail dP.1 dP.2 (aPos.trans L),
        actualBadMass_eq_tail eP.1 eP.2 U] at H
      have e := sub_nonneg.mpr (cdf_le_one_actual d k n)
      have f := sub_nonneg.mpr (cdf_le_one_actual (d+2) k n)
      have z := (mul_le_mul_of_nonneg_right L.le e)
      have z' := (mul_le_mul_of_nonneg_right (actualSimpleMass_le_one (explicitPairing (d+2) n)) f)
      rw [one_mul] at z'
      have sq := ((sq_le_sq₀ (mul_nonneg aPos.le e) (mul_nonneg (aPos.trans L).le e)).2 z)
      have sq' : (a*(1-cdf d k n))^2 ≤ C*(1-cdf (d+2) k n) :=
        sq.trans (H.trans (mul_le_mul_of_nonneg_left z' hC))
      have root := le_sqrt_of_sq_le sq'
      exact (le_div_iff₀ aPos).mpr (by simpa only [mul_comm a] using root)
  have hs := (tendsto_const_nhds (x:= (1:ℝ))).sub claim
  simpa only [sub_zero,sub_sub_cancel] using hs

#print axioms actualBadMass_as_config
#print axioms cdf_down_two_from_bad_mass
end Response.Regular.DotOuter
