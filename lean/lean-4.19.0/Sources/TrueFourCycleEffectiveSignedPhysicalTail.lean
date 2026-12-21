module

public import TrueFourCycleEffectiveSignedPrefixDifferenceFactor
public import TrueFourCycleEffectiveSignedWordRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 4200000 in
/-- Keep the physical closing-edge mask and the mixing denominator throughout the
signed long-tail replacement. The right factor remains arbitrary, e.g. a central
vertex/face followed by the opposite signed arm. -/
theorem effective_signed_physical_left_tail
    {N Δ : ℕ} (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a)
    (hPool : ∀ a, Eligible g a → a∈os) (hSort : ∀ e∈g.toFinset, e.1<e.2)
    (hBounds : ∀ e∈g.toFinset, e.2<N) (hΔ : ∀ e∈g.toFinset,(edgeHitChoices os e).card≤Δ)
    (D : ℝ) (hD : 0<D) (u : GraphVertex g)
    (W W₀ : ℝ → EffectiveEucEnd (effectivePhysicalSpoke g u))
    (hW : Continuous W) (hW₀ : Continuous W₀)
    {C : ℝ} (hC : 0≤C) (hCap : ∀ t, ‖W t‖≤C) (hCap₀ : ∀ t, ‖W₀ t‖≤C)
    (k : ℕ) {S a b d ρ p q Q : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤S)
    (hd : 0≤d) (hρ : 0≤ρ) (hρ₁ : ρ≤1/2) (hp : 0≤p) (hq : 0≤q) (hQ₀ : 0≤Q)
    (H : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    (hQ : ∀ j, columnAbs H j≤Q)
    (hW₀line : ∀ t, effectiveOperatorMatrix (W₀ t)=effectivePhysicalLink g u D)
    (hRel : ∀ t∈Set.Icc a b, ∀ i j,
      |effectiveOperatorMatrix (W t) i j-effectivePhysicalLink g u D i j|≤
        ρ*effectivePhysicalLink g u D i j)
    (hFlat : ∀ z : Fin (k+1)→ℝ, EffectiveOrderedMarkWindow z (k+1) a b →
      ∀ i j, |effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W t)) (k+1) z i j|≤
        d*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹)
    (hSuf : ∀ t∈Set.Icc a b, ∀ j, columnAbs (effectiveArmTotal W false a t) j≤p)
    (hSufDiff : ∀ t∈Set.Icc a b, ∀ j,
      columnAbs (effectiveArmTotal W false a t-effectiveArmTotal W₀ false a t) j≤q) :
    effectiveOccupiedAbs (fun i j=>D*effectivePhysicalLink g u D i j)
      ((effectiveSignedLeftTail W k a b-effectiveSignedLeftTail W₀ k a b)*H)≤
      (Δ:ℝ)*((1+2*ρ)^(k+1)*d)*((b-a)^(k+1)/((k+1).factorial:ℝ))*
        (((1+2*ρ)^(k+1)-1)*p+q)*Q := by
  let I := effectivePhysicalSpoke g u
  let cardR : ℝ := Fintype.card I
  let d₁ := (1+2*ρ)^(k+1)*d*cardR⁻¹
  let κ := (1+2*ρ)^(k+1)-1
  let M : Matrix I I ℝ := fun i j=>D*effectivePhysicalLink g u D i j
  have hκ : 0≤κ := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hd₁ : 0≤d₁ := by
    have hm : 0≤cardR := by unfold cardR; positivity
    unfold d₁
    positivity
  have hM (i j : I) : 0≤M i j :=
    mul_nonneg hD.le (effective_physical_link_nonneg g u hD.le i j)
  have hWord (z : Fin (k+1)→ℝ) (hz : EffectiveOrderedMarkWindow z (k+1) a b) :
      (∀ i j : I, |effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W₀ t)) (k+1) z i j|≤d₁) ∧
      ∀ i j : I, |effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W t)) (k+1) z i j-
        effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W₀ t)) (k+1) z i j|≤κ*d₁ := by
    have H₀ := effective_flat_words_rebase (effectivePhysicalLink g u D)
      (fun t=>effectiveOperatorMatrix (W t)) (List.ofFn z) hρ hρ₁
      (effective_physical_link_nonneg g u hD.le)
      (fun t ht i j=>by
        obtain ⟨v,rfl⟩ := List.mem_ofFn.mp ht
        exact hRel (z v) (⟨(hz.2 v v.isLt).le,(hz.1.1 v v.isLt).le⟩) i j)
      (fun i j=>by rw [←effective_phase_word_product_list]; exact hFlat z hz i j)
    simp only [List.length_ofFn] at H₀
    have hPow : effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W₀ t)) (k+1) z =
        effectivePhysicalLink g u D ^ (k+1) := by
      rw [effective_phase_word_product_list]
      rw [show (fun t=>effectiveOperatorMatrix (W₀ t)) = (fun _=>effectivePhysicalLink g u D) from funext hW₀line]
      rw [List.map_const',List.prod_replicate,List.length_ofFn]
    refine ⟨fun i j=>?_, fun i j=>?_⟩
    · rw [hPow]
      exact (H₀.1 i j).trans_eq (by unfold d₁; ring)
    · rw [hPow,effective_phase_word_product_list]
      refine (H₀.2 i j).trans (mul_le_mul_of_nonneg_left ?_ hκ)
      have hh : 0≤d*cardR⁻¹ := by
        have hm : 0≤cardR := by unfold cardR; positivity
        positivity
      have hPower : (1:ℝ)≤(1+2*ρ)^(k+1) := one_le_pow₀ (by linarith)
      exact (le_mul_of_one_le_left hh hPower).trans_eq (by unfold d₁; ring)
  have hR := effective_signed_left_tail_difference_with_factor W W₀ hW hW₀ hC hCap hCap₀ k
      ha hab hb hd₁ hκ hp hq M H hM hQ (fun z hz=>(hWord z hz).1) (fun z hz=>(hWord z hz).2)
      hSuf hSufDiff
  letI := effective_physical_spoke_nonempty g u
  have hm : 0<cardR := by unfold cardR I; exact_mod_cast Fintype.card_pos
  have hRows := (effective_physical_link_rows g os hw hPool hSort hBounds hΔ D hD.le u).1
  have hMrow (i : I) : ∑ j,M i j≤(Δ:ℝ) := by
    unfold M
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hRows i) hD.le).trans_eq
      (by rw [←mul_assoc,mul_comm D (Δ:ℝ),mul_assoc,mul_inv_cancel₀ hD.ne',mul_one])
  have hmass : ∑ i,∑ j,M i j≤cardR*(Δ:ℝ) := by
    simpa [cardR] using sum_le_sum (s:=univ) (fun i _=>hMrow i)
  have hspan : 0≤b-a := sub_nonneg.mpr hab
  refine hR.trans ((mul_le_mul_of_nonneg_right hmass (by positivity)).trans_eq ?_)
  unfold d₁ κ
  field_simp [hm.ne']
  ring
#print axioms effective_signed_physical_left_tail
end
end JSP960.TrueFourCycle
