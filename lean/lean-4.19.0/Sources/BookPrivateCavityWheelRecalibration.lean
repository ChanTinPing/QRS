module

public import BookPrivateCavityWheelTraceAsymptotic
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival JSP960.RemovalTerminalLaw
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

noncomputable def manuscriptDensity (N m₀ : ℝ) (i : ℕ) : ℝ :=
  N * (2*wheelCutMass m₀ i/N^2)^2

theorem manuscriptDensity_eq (N : ℕ) (hN : 1 < N) {m₀ : ℝ}
    (hm₀ : m₀ = (N:ℝ)*((N:ℝ)-1)/2) (i : ℕ) :
    manuscriptDensity N m₀ i = (1-(N:ℝ)⁻¹)^2 * wheelCutDensity N m₀ i := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hN₀ : (0:ℝ) < N := by linarith
  have ht : (0:ℝ) < (N:ℝ)-1 := by linarith
  unfold manuscriptDensity wheelCutDensity
  have h : 2*wheelCutMass m₀ i/(N:ℝ)^2 =
      (1-(N:ℝ)⁻¹)*(wheelCutMass m₀ i/m₀) := by
    have hm₀' : m₀ ≠ 0 := by rw [hm₀]; positivity
    field_simp [hN₀.ne',hm₀']
    rw [hm₀]
    ring
  rw [h,mul_pow]
  ring

theorem manuscriptDensity_calibration (N : ℕ) (hN : 1 < N) {m₀ : ℝ}
    (hm₀ : m₀ = (N:ℝ)*((N:ℝ)-1)/2) (i : ℕ)
    {x ξ : ℝ} (hξ : 0 ≤ ξ) (hx : |x-manuscriptDensity N m₀ i| ≤ ξ*manuscriptDensity N m₀ i) :
    |x-wheelCutDensity N m₀ i| ≤ (ξ+2/(N:ℝ))*wheelCutDensity N m₀ i := by
  let D := wheelCutDensity N m₀ i
  let d := manuscriptDensity N m₀ i
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hNinv0 : 0 ≤ (N:ℝ)⁻¹ := inv_nonneg.mpr hN0.le
  have hNinv1 : (N:ℝ)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_one hN0).mpr hN'.le
  have hD : 0 ≤ D := by dsimp [D,wheelCutDensity]; positivity
  have he : d = (1-(N:ℝ)⁻¹)^2*D := manuscriptDensity_eq N hN hm₀ i
  have hdD : d ≤ D := by
    rw [he]
    have h := pow_le_one₀ (show 0 ≤ 1-(N:ℝ)⁻¹ by linarith)
      (show 1-(N:ℝ)⁻¹ ≤ 1 by linarith) (n:=2)
    exact (mul_le_mul_of_nonneg_right h hD).trans_eq (one_mul D)
  have hh : D-d ≤ (2/(N:ℝ))*D := by
    rw [he]
    have h := mul_le_mul_of_nonneg_right
      (show 1-(1-(N:ℝ)⁻¹)^2 ≤ 2/(N:ℝ) by
        rw [div_eq_mul_inv]; nlinarith [sq_nonneg ((N:ℝ)⁻¹)]) hD
    linarith only [h]
  calc
    _ = |(x-d)+(d-D)| := by congr 1; ring
    _ ≤ |x-d|+|d-D| := abs_add_le _ _
    _ ≤ ξ*D+(2/(N:ℝ))*D := by
      rw [abs_of_nonpos (sub_nonpos.mpr hdD)]
      exact add_le_add (hx.trans (mul_le_mul_of_nonneg_left hdD hξ)) (by linarith)
    _ = _ := by ring

theorem physical_offer_count_eq_edgeHits (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (e : CutEdge g) :
    ((physicalCatalog g os hw).offers e).card = (edgeHitChoices os e.1).card := by
  classical
  let f : CutFace os ↪ Offer := ⟨Subtype.val,Subtype.val_injective⟩
  have he : ((physicalCatalog g os hw).offers e).map f = edgeHitChoices os e.1 := by
    ext a
    simp only [edgeHitChoices,Finset.mem_map,mem_physicalCatalog,Finset.mem_filter]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.2,mem_faceEdges.mp ha⟩
    · rintro ⟨ha,he⟩
      exact ⟨⟨a,ha⟩,mem_faceEdges.mpr he,rfl⟩
  rw [← he,Finset.card_map]

theorem physical_counts_from_live_guard (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) {D δ : ℝ} (hD : 0 < D)
    (hδ : δ ≤ 1/2) (hDmin : 4 ≤ D)
    (hCount : ∀ e ∈ g.toFinset,
      |((edgeHitChoices os e).card:ℝ)-D| ≤ δ*D) :
    (∀ e, (((physicalCatalog g os hw).offers e).card : ℝ)/D ≤ 2) ∧
    (∀ e, |1 - (((physicalCatalog g os hw).offers e).card : ℝ)/D| ≤ δ) ∧
    (∀ e, 2 ≤ ((physicalCatalog g os hw).offers e).card) := by
  have hb (e : CutEdge g) := abs_le.mp (hCount e.1 e.2)
  have hs := mul_le_mul_of_nonneg_right hδ hD.le
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · rw [physical_offer_count_eq_edgeHits g os hw e]
    apply (div_le_iff₀ hD).mpr
    linarith [ (hb e).2 ]
  · rw [physical_offer_count_eq_edgeHits g os hw e]
    have he : 1-((edgeHitChoices os e.1).card:ℝ)/D =
        -( ((edgeHitChoices os e.1).card:ℝ)-D)/D := by field_simp [hD.ne']; ring
    rw [he,abs_div,abs_neg,abs_of_pos hD]
    exact (div_le_iff₀ hD).mpr (hCount _ e.2)
  · rw [physical_offer_count_eq_edgeHits g os hw e]
    exact_mod_cast (show (2:ℝ) ≤ (edgeHitChoices os e.1).card by linarith [(hb e).1])

end JSP960.BookPrivateCavity

