module

public import RemovalTerminalLawEarlyTrackingBFLRoleStateChildren
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

theorem bflRole_actual_count_ratios_before_exit
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (w : List LadderLetter) (hW : BFLBoundedWord M w)
    (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hWidth : ζ z.index*(w.length:ℝ)*(3:ℝ)^(3*M)≤1/512)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1) :
    let W := (bflPhysicalWordCount w a b z.graph:ℝ)
    let S := bflPhysicalWordScale N (p z.index) w
    0<W ∧ W≤(257/256:ℝ)*S ∧ S≤(257/256:ℝ)*W := by
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  let W := (bflPhysicalWordCount w a b z.graph:ℝ)
  let S := bflPhysicalWordScale N (p z.index) w
  have hS : 0<S := bflTemplateScale_pos _ _ hN hp _
  change 0<W ∧ W≤(257/256:ℝ)*S ∧ S≤(257/256:ℝ)*W
  have H : |W/S-1|≤1/512 :=
    (bflRole_actual_all_counts_from_strips hM p ζ z a b hab w hW hp hζ hGood).trans hWidth
  obtain ⟨hl,hu⟩ := abs_le.mp H
  have hL : (511/512:ℝ)*S≤W := (le_div_iff₀ hS).mp (by linarith only [hl])
  have hU : W≤(513/512:ℝ)*S := (div_le_iff₀ hS).mp (by linarith only [hu])
  exact ⟨by linarith only [hL,hS],by linarith only [hU,hS],by linarith only [hL,hS]⟩

end JSP960.RemovalTerminalLaw
