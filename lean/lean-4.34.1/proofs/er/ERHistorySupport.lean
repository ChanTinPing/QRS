module

public import ERHistoryCode
public import ERPriceSupport
@[expose] public section

/-! Conditional supports at depth D are bounded by letter codes of
length at most the cutoff plus two, uniformly in D. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable (hs : Stationary hk H.ν H.U hd H.build)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (know : K.knows (fun a => a.val.1.1))

include hs know

theorem leaf_small (j : Z l) :
    small K (leafPacket (actual hd hk H) (reflectTag hd hk H) j) ((k+1)^(l+2)) := by
  apply small_of_code K _ (fun x i => (x i).incoming) know
  · intro x y hx hy letters h
    apply star_injective hd hk H j x y hx hy letters
    intro i
    simpa only [leafPacket,reflectTag,Stock.reverse_val hd _
      Prod.swap (symmetric hk H.ν H.U hd H.build hs),Prod.swap] using h i
  simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem edge_small :
    small K (edgePacket (reflectTag hd hk H) (marginal hd (actual hd hk H))) ((k+1)^(l+2)) := by
  apply small_of_code K _ (fun a => (a.val.1.2,a.val.2.2)) know
  · intro x y _ _ letters h
    have h₁ := h (finTwoEquiv.symm false)
    have h₂ := h (finTwoEquiv.symm true)
    simp only [edgePacket,Equiv.apply_symm_apply,Bool.false_eq_true,↓reduceIte,
      reflectTag,Stock.reverse_val hd _ Prod.swap (symmetric hk H.ν H.U hd H.build hs),
      Prod.swap] at h₁ h₂
    obtain ⟨le₁,le₂⟩ := Prod.mk.inj letters
    exact Subtype.ext (Prod.ext (Prod.ext h₁ le₁) (Prod.ext h₂ le₂))
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,← sq]
  exact Nat.pow_le_pow_right (by omega) (by omega)

#print axioms leaf_small
#print axioms edge_small
end Response.ERLower.WordKernel
