module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import BookJointSurvivalPaddedPrefixSpread
@[expose] public section

/-! The fixed dummy lives only in support geometry. In marked and
overflow series its cost is precisely one reciprocal prefix density,
not an extra vertex choice or a modification of the prefix law. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AnnealFixed
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem subset_insert_iff_erase_subset {A S : Finset Edge} (y : Edge) :
    A⊆insert y S ↔ A.erase y⊆S := by
  constructor
  · intro h e he
    obtain ⟨hne,hA⟩ := Finset.mem_erase.mp he
    exact (Finset.mem_insert.mp (h hA)).resolve_left hne
  · intro h e he
    by_cases hh : e=y
    · exact Finset.mem_insert.mpr (Or.inl hh)
    · exact Finset.mem_insert.mpr (Or.inr (h (Finset.mem_erase.mpr ⟨hh,he⟩)))

theorem one_fake_spread_loss
    {H : Type*} (Q : OutcomeLaw H) (host : H→Graph) (good : H→Bool)
    (y : Edge) (cap : ℕ) (p : ℝ) (hp : 0<p) (hp' : p≤1)
    (hS : ∀ X : Finset Edge,X.card≤cap → prob Q (bareSeed host good X)≤p^X.card)
    (X : Finset Edge) (hX : X.card≤cap) :
    prob Q (fun h=>good h && decide (X⊆(y::host h).toFinset))≤p⁻¹*p^X.card := by
  classical
  have hEq : (fun h=>good h && decide (X⊆(y::host h).toFinset)) =
      bareSeed host good (X.erase y) := by
    funext x
    unfold bareSeed
    simp only [List.toFinset_cons,subset_insert_iff_erase_subset]
  have hPrice := hS (X.erase y) ((Finset.card_le_card (Finset.erase_subset _ _)).trans hX)
  rw [hEq]
  refine hPrice.trans ?_
  by_cases hy : y∈X
  · have hCard : (X.erase y).card+1=X.card := by
      rw [Finset.card_erase_of_mem hy]
      have hPos := Finset.card_pos.mpr ⟨y,hy⟩
      omega
    rw [←hCard,pow_succ]
    have hInv := inv_mul_cancel₀ hp.ne'
    apply le_of_eq
    calc
      p^(X.erase y).card = p^(X.erase y).card*(p⁻¹*p) := by rw [hInv,mul_one]
      _ = p⁻¹*(p^(X.erase y).card*p) := by ring
  · rw [Finset.erase_eq_of_not_mem hy]
    have hInv : 1≤p⁻¹ := (one_le_inv₀ hp).mpr hp'
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hInv (pow_nonneg hp.le X.card)

end
end JSP960.TrueFourCycle
