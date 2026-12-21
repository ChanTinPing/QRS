module

public import RegularTapeGraph
public import RegularMarkLaw
@[expose] public section

/-! Reject every short cycle and every longer cycle whose consecutive
vertices share a colour on each edge. The test only reads the prescribed
vertices and forces simplicity of the retained pairing. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

open Marked

abbrev Word (k d : ℕ) := Fin d → Option (Fin k)

def menuRule (k d : ℕ) : BanRule d (Word k d) :=
  fun _ P y => P.card ≤ 2 ∨ ∀ e ∈ P, ∃ c, c ∈ Twin.menu (y e.1.1) ∧ c ∈ Twin.menu (y e.2.1)

theorem menu_reads {n d k : ℕ} (P : Pattern n d) : reads P (menuRule k d n P) := by
  intro x y he
  unfold menuRule
  refine or_congr Iff.rfl (forall_congr' fun e => forall_congr' fun hp => ?_)
  rw [he _ (mem_union_left _ (mem_image_of_mem _ hp)),
    he _ (mem_union_right _ (mem_image_of_mem _ hp))]

variable {d k : ℕ} (E : Ensemble) (τ : (n : ℕ) → socket n d → socket n d)
    (project : (n : ℕ) → E.Sample n → Config d n)
    (tape : (n : ℕ) → E.Sample n → Fin n → Word k d)
    (hr : records E τ project (readBan E tape (menuRule k d)))

include hr in
theorem no_ban {n : ℕ} {ω : E.Sample n} (hw : E.keep n ω)
    (i : ℕ) (P : Pattern n d) (hp : P ∈ rings n d i)
    (hit : fits (τ n) (project n ω) P) : ¬ menuRule k d n P (tape n ω) := by
  intro hb
  have he := E.clear n ω hw i
  rw [hr] at he
  have hm : P ∈ (rings n d i).filter (bans E τ project (readBan E tape (menuRule k d)) n ω) :=
    mem_filter.mpr ⟨hp,hit,hb⟩
  rw [card_eq_zero.mp he] at hm
  exact notMem_empty _ hm

include hr in
theorem retained_simple {n : ℕ} {ω : E.Sample n} (hw : E.keep n ω)
    (hi : Function.Involutive (τ n)) (hf : ∀ i, τ n i ≠ i) :
    ∃ G, realizes G (mate (τ n) (project n ω)) := by
  let σ := project n ω
  have inv : Function.Involutive (mate (τ n) σ) := by
    intro i
    simp [mate,hi _]
  have free (i) : mate (τ n) σ i ≠ i :=
    fun h => hf (σ.symm i) (by simpa [mate] using congrArg σ.symm h)
  apply (simple_iff inv free).mpr
  funext i
  rw [← short_occurrences _ _ hi i]
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun P hp => ?_
  obtain ⟨hm,hit⟩ := mem_filter.mp hp
  have hP : P ∈ rings n d i.val := by
    fin_cases i <;> exact hm
  apply no_ban E τ project tape hr hw i.val P hP hit
  exact Or.inl (by rw [(rings_circuit i.val P hP).2]; omega)

#print axioms retained_simple
end Response.Regular.PairingLimit
