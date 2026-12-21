module

public import Response.Regular.SlotCentred
public import Response.Regular.SlotFlip
public import Response.Regular.SlotIdentity
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

theorem sandwich {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (M : Matrix J K ℝ) (R : Matrix J J ℝ) (G : Matrix K K ℝ) (t : ℝ) :
    (1-R*(t • (M*G*Mᴴ))).det = (1-t • ((Mᴴ*R*M)*G)).det := by
  rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.smul_mul,det_one_sub_mul_comm,
    Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem gram_id {J K : Type} [DecidableEq X]
    (U : Matrix J X ℝ) (V : Matrix K X ℝ) (p : X → ℝ) :
    let P := diagonal p
    Split.stack U V * P * (Split.stack U V)ᴴ =
      fromBlocks (Split.con P U) (U*P*Vᴴ) (U*P*Vᴴ)ᴴ (Split.con P V) := by
  intro P
  rw [Split.stack_mul,Split.adj,Split.blocks,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose]
  have e : Pᴴ = P := by simp [P]
  rw [e,← Matrix.mul_assoc V P]
  rfl

set_option synthInstance.maxSize 4096
open scoped Classical

def correction (f : X → Fin (n+1) → A × A) (p : X → ℝ) (H : A → A → ℝ) :=
  raw f H * diagonal p * (raw f H)ᴴ - baseline (n+1) H

include g in
theorem signed_path (sym : ∀ a b, H a b = H b a) (l : Lone H o) (t : ℝ) :
    detPair (Mesh.path f p H o t) =
      (1 - t • (flip (n+1) H * correction f p H)).det := by
  unfold detPair Mesh.path Split.path
  rw [← gram_id,centered_gram g sym o]
  have e := complete sym l n
  let R := reversal (Option (Dir H))
  let M := rotate (n+1) H o
  have eq : M * (raw f H * diagonal p * (raw f H)ᴴ) * Mᴴ + extra H - 1 =
      M * correction f p H * Mᴴ := by
    conv_lhs => rw [← e]
    rw [add_sub_add_right_eq_sub,correction,Matrix.mul_sub,Matrix.sub_mul]
  rw [eq]
  exact (sandwich M R (correction f p H) t).trans (by rw [show Mᴴ*R*M = flip (n+1) H from flip_eq g sym l])

end Response.Regular.Slot
