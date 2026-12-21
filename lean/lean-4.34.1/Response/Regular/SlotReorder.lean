module

public import Response.Regular.SlotLimit
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

variable {C : Type} [Fintype C] [DecidableEq C]

theorem reordered (σ : Equiv.Perm (Fin d)) (x : Fin d → Option C) :
    Response.Regular.absent (hardSet C) (x ∘ σ) = Response.Regular.absent (hardSet C) x := by
  ext a
  simp only [Response.Regular.absent,mem_sdiff,mem_image,mem_univ,true_and,Function.comp_apply]
  conv_rhs => rw [σ.surjective.exists]

theorem pin (σ : Equiv.Perm (Fin (d+1))) (x : Fin (d+1) → Option C) (i : Fin (d+1)) :
    Response.Regular.absent (hardSet C) (without (x ∘ σ) i) = Response.Regular.absent (hardSet C) (without x (σ i)) := by
  ext a
  simp only [Response.Regular.absent,mem_sdiff,mem_image,mem_univ,true_and,Function.comp_apply,without]
  apply and_congr_right'
  apply not_congr
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨k,e⟩ := Fin.exists_succAbove_eq (σ.injective.ne (Fin.succAbove_ne i j))
    exact ⟨k,by rw [e,h]⟩
  · rintro ⟨j,h⟩
    have ne : σ.symm ((σ i).succAbove j) ≠ i := by
      intro e
      exact Fin.succAbove_ne (σ i) j ((σ.symm_apply_eq).mp e)
    obtain ⟨k,e⟩ := Fin.exists_succAbove_eq ne
    exact ⟨k,by rw [e,σ.apply_symm_apply,h]⟩

theorem signal_perm (σ : Equiv.Perm (Fin (d+1))) (x : Fin (d+1) → Option C)
    (i : Fin (d+1)) : portPair (x ∘ σ) i = portPair x (σ i) := by
  unfold portPair signal
  simp only [pin,Function.comp_apply]

def shuffle (σ : Equiv.Perm (Fin d)) : Equiv.Perm (GoodWord C d) where
  toFun x := ⟨x.val ∘ σ,by rw [reordered]; exact x.property⟩
  invFun x := ⟨x.val ∘ σ.symm,by rw [reordered]; exact x.property⟩
  left_inv x := Subtype.ext (funext fun i => by simp)
  right_inv x := Subtype.ext (funext fun i => by simp)

theorem weight_perm (p : ℝ) (σ : Equiv.Perm (Fin d)) (x : GoodWord C d) :
    starLaw p (shuffle σ x).val = starLaw p x.val := by
  change starLaw p (x.val ∘ σ) = _
  have e : wordMass (plantedLetter C p) (x.val ∘ σ) =
      wordMass (plantedLetter C p) x.val :=
    Equiv.prod_comp σ (fun i => plantedLetter C p (x.val i))
  rw [starLaw,starLaw,reordered,e]

end Response.Regular.Slot
