module

public import BookPrivateCavitySameMStaticTrueDegreeAuxScalar
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators
noncomputable section

theorem degree_aux_shared_step_envelope (T : Finset Offer) (good : ℕ→Graph→Prop)
    (i : ℕ) (z : DegreeAuxState) (F : Finset Edge) (hF : F⊆z.graph.toFinset)
    (hND : z.graph.Nodup) (hM : F.card+3≤z.graph.toFinset.card)
    (δ ε β : ℝ) (hδ : 0≤δ) (hδ1 : δ<1) (hε : 0≤ε) (hε1 : ε≤1)
    (hβ : (F.card:ℝ)*((1+δ)/(1-δ))≤β)
    (hβF : (F.card:ℝ)*(z.graph.toFinset.card:ℝ)≤β*((z.graph.toFinset.card:ℝ)-2))
    (hGood : degreeAuxTrue T good i z → ∃ Y : ℝ,0<Y ∧
      2*δ*(F.card:ℝ)*Y+(F.card.choose 2:ℝ)≤ε*(F.card:ℝ)*Y ∧
      ∀ e∈z.graph,(1-δ)*Y≤((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ)≤(1+δ)*Y) :
    let m : ℝ := z.graph.toFinset.card
    1-3*β/m≤degreeAuxSeedStay T good F i z ∧
    degreeAuxSeedStay T good F i z≤Real.exp (-(3*(F.card:ℝ)*(1-ε)/m)) := by
  intro m
  have hmn : (F.card:ℝ)+3≤m := by dsimp [m]; exact_mod_cast hM
  have hmp : 0<m := by linarith [show (0:ℝ)≤F.card by positivity]
  have hmp2 : 0<m-2 := by linarith [show (0:ℝ)≤F.card by positivity]
  by_cases hT : degreeAuxTrue T good i z
  · rw [degree_aux_true_core T good F i z hF hT hND]
    obtain ⟨Y,hY,hrel,hRow⟩ := hGood hT
    have hn : z.graph.toFinset.Nonempty := card_pos.mp (by omega)
    have hSeed : ∀ e∈F,e∈z.graph := fun e he=>List.mem_toFinset.mp (hF he)
    have hHigh := t4_step_seed_hit_upper T F z.graph hSeed hT.2.2 hn Y δ hY hδ hδ1 hRow
    have hLow := good_state_seed_hit_relative T F z.graph hSeed hT.2.2 hn Y δ ε hY hδ hε hε1 hRow hrel
    have hB : (3*(F.card:ℝ)*((1+δ)/(1-δ)))/m≤3*β/m := by
      apply div_le_div_of_nonneg_right _ hmp.le
      linarith only [hβ]
    constructor
    · linarith only [hHigh.trans hB]
    · exact (sub_le_sub_left hLow 1).trans (by
        have hh := Real.add_one_le_exp (-(3*(F.card:ℝ)*(1-ε)/m))
        linarith only [hh])
  · rw [degree_aux_fallback_core T good F i z hF hT]
    obtain ⟨hLo,hHi⟩ := uniform_three_ratio_bounds z.graph.toFinset.card F.card hM
    have hBl : (F.card:ℝ)/(m-2)≤β/m := (div_le_div_iff₀ hmp2 hmp).mpr hβF
    have hNeg : -3*(F.card:ℝ)/m≤-(3*(F.card:ℝ)*(1-ε)/m) := by
      rw [show (-3:ℝ)*(F.card:ℝ)=-(3*(F.card:ℝ)) by ring,neg_div]
      have hh : 3*(F.card:ℝ)*(1-ε)≤3*(F.card:ℝ) := by
        nlinarith only [mul_nonneg hε (show (0:ℝ)≤F.card by positivity)]
      exact neg_le_neg ((div_le_div_of_nonneg_right hh hmp.le))
    have hL : 1-3*β/m≤1-3*(F.card:ℝ)/(m-2) := by
      simp only [mul_div_assoc]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hBl (by norm_num)) _
    exact ⟨hL.trans hLo,hHi.trans (Real.exp_le_exp.mpr hNeg)⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
