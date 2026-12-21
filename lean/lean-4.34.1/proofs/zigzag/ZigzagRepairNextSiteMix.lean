module

public import ZigzagTransAssembly
public import ZigzagTransSites
@[expose] public section

/-! Flatten a mixture over retained sites into the single finite index
set used by the conditional second moment. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Transition
open Witness
variable {V U : Block n} {P Q : Finset (Block n)} {G : Graph n}
  {g m c K : ℕ} {room : Block n → Prop} {upper : Bool} {D : ℝ}

variable {I : Type} [Fintype I] {δ R ε : ℝ} {x t f : ℕ}

theorem sites_sum {X : Type} (S : Finset X) (f : X → ℝ) :
    (∑ i : S, f i.val) = ∑ i ∈ S, f i := sum_attach S f

theorem mix_pair {B : I → Type} (S : ∀ i, Finset (B i)) (α : I → ℝ) (p : ∀ i, B i → ℝ)
    (F : ∀ i j, B i → B j → ℝ)
    (A : (Σ i, ↥(S i)) → (Σ i, ↥(S i)) → ℝ) (N : ℝ)
    (eq : ∀ i j (σ : S i) (τ : S j), N*A ⟨i,σ⟩ ⟨j,τ⟩ = F i j σ.val τ.val) :
    N * (∑ u : (Σ i, ↥(S i)), ∑ v : (Σ i, ↥(S i)), (α u.1 * p u.1 u.2.val) * (α v.1 * p v.1 v.2.val) * A u v) =
      ∑ i, α i * ∑ j, α j * ∑ σ ∈ S i, p i σ * ∑ τ ∈ S j, p j τ * F i j σ τ := by
  simp only [Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sites_sum (S i)]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sites_sum (S j)]
  refine sum_congr rfl fun τ _ => ?_
  rw [← eq i j σ τ]
  ring

theorem mix_mass {B : I → Type} (S : ∀ i, Finset (B i)) (α : I → ℝ) (p : ∀ i, B i → ℝ)
    (mass : ∑ i, α i = 1) (prob : ∀ i, ∑ σ ∈ S i, p i σ = 1) :
    (∑ u : (Σ i, ↥(S i)), α u.1 * p u.1 u.2.val) = 1 := by
  rw [Fintype.sum_sigma]
  simp_rw [← mul_sum,sites_sum,prob,mul_one]
  exact mass

theorem mix_le (α : I → ℝ) (nn : ∀ i, 0 ≤ α i) (mass : ∑ i, α i = 1)
    (F : I → ℝ) {s : ℝ} (bound : ∀ i, F i ≤ s) :
    ∑ i, α i * F i ≤ s :=
  (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bound i) (nn i))).trans_eq
    (by rw [←sum_mul,mass,one_mul])

#print axioms mix_pair
end Transition

end Response.Zigzag.Replica.FibreRepair
