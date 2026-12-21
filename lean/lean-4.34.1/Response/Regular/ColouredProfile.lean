module

public import Response.Regular.ColouredPins
public import Response.Regular.ProfileFloor
public import Response.Regular.ResidualClass
@[expose] public section

open Finset Equiv Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Coloured

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype C] [LinearOrder C] {n : ℕ} {p η : ℝ} {g : FixedInput C n p}

def density (k : ℕ) := 1/(200*(k:ℝ)^2)

theorem port_floor (P : StarProfile V E g η) (he : η ≤ 1)
    (hl : ∀ a, 2/5 ≤ Fintype.card C * plantedLetter C p a)
    (φ : E × Bool ≃ V × Fin (n+1)) {x : StarTape V C (n+1)} (h : x ∈ typeSet V P.t) :
    floor (tapePort x) univ
      (2*((Fintype.card (V × Fin (n+1)):ℝ)*density (Fintype.card C))) := by
  intro w _
  let a := tapePort x w
  have eq : colourSize (tapePort x) a = histogram (tapePort x ∘ φ) a := by
    rw [colourSize,← Fintype.card_subtype]
    apply Fintype.card_congr
    exact (φ.subtypeEquiv (fun _ => Iff.rfl)).symm
  have b := P.port_type φ h a
  rw [← eq,Fintype.card_congr φ] at b
  have p0 : 0 < (colourSize (tapePort x) a:ℝ) := by
    exact_mod_cast card_pos.mpr (show (univ.filter fun z => tapePort x z = a).Nonempty from
      ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have t := P.port_floor he hl a (pos_of_mul_pos_right (p0.trans_eq b) (by positivity))
  have hk : 0 < (Fintype.card C:ℝ) := by exact_mod_cast (show 0 < Fintype.card C from
    lt_of_lt_of_le (by decide : 0 < 2) g.many)
  simp only [eq_comm (a:=tapePort x w)]
  change _ ≤ (colourSize (tapePort x) a:ℝ)
  rw [b,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold density
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [t,add_one_le_exp 1]

open Response.Regular.Residual

def actual [DecidableEq E] (φ : E × Bool ≃ V × Fin (n+1)) (x : StarTape V C (n+1)) :
    Coloured (tapePort x) univ (pairs φ x) (mates φ) where
  turn σ _ := (groupedNet φ σ).turn
  free σ _ i _ := Twin.turns φ σ i
  stays _ _ _ _ := mem_univ _
  sw a b σ := switchSlots φ a b * σ
  twice a _ b _ := by
    intro σ
    exact Equiv.ext fun z => by
      simp only [Equiv.Perm.mul_apply,switchSlots,Equiv.trans_apply,Equiv.apply_symm_apply,
        Equiv.swap_apply_self,Equiv.symm_apply_apply]
  into a _ b _ same σ h := mem_filter.mpr ⟨mem_univ _,switching_preserves (mem_filter.mp h).2 same⟩
  action a _ b _ σ _ := switched φ σ a b

end Response.Regular.Coloured
