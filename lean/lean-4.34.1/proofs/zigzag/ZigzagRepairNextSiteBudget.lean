module

public import ZigzagRepairNextSiteMix
public import ZigzagRepairNextSiteMasks
public import ZigzagRepairNextLambdaAverage
@[expose] public section

/-! The mixture over the chosen matchings and their retained
permutations is a probability distribution on conditional entries. -/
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

set_option maxHeartbeats 1500000 in
theorem trial_budget (a : I → Trial G (c+1) K room) (α : I → ℝ)
    (nn : ∀ i, 0 ≤ α i) (mass : ∑ i, α i = 1)
    (geom : Geometry n c g m D) (ht : 3*tolerance n ≤ 1/2)
    (hs : ∀ i, Supports (seen G (c+1)) (a i).V (a i).P)
    (entry : ∀ i, ↥(sites (seen G (c+1)) (a i).V (a i).P) → Entry G (c+1) K g)
    (F L : ∀ i j, (a i).Site → (a j).Site → ℝ)
    (split : ∀ i j σ τ X, (entry i σ).active m D X → (entry j τ).active m D X →
      (a i).closePairs (a j) m D σ.val τ.val ∨ (a i).farPairs (a j) m D σ.val τ.val)
    (first : ∀ i σ, (entry i σ).loss ≤ ε)
    (feq : ∀ i j σ τ, ((fibre (seen G (c+1))).card:ℝ)*(entry i σ).short (entry j τ) =
      F i j σ.val τ.val)
    (leq : ∀ i j σ τ, ((fibre (seen G (c+1))).card:ℝ)*(entry i σ).long (entry j τ) =
      L i j σ.val τ.val)
    (short : ∀ i j, (∑ σ ∈ sites (seen G (c+1)) (a i).V (a i).P,
      siteMass (seen G (c+1)) (a i).P σ *
        ∑ τ ∈ sites (seen G (c+1)) (a j).V (a j).P, siteMass (seen G (c+1)) (a j).P τ *
          (if (a i).closePairs (a j) m D σ τ then F i j σ τ else 0)) ≤ 1+ε)
    (long : ∀ i, (∑ j, α j * (∑ σ ∈ sites (seen G (c+1)) (a i).V (a i).P,
      siteMass (seen G (c+1)) (a i).P σ *
        ∑ τ ∈ sites (seen G (c+1)) (a j).V (a j).P, siteMass (seen G (c+1)) (a j).P τ *
          (if (a i).farPairs (a j) m D σ τ then L i j σ τ else 0))) ≤ δ) :
    ConditionalBudget G (c+1) K (2*(8/D+ε)+(ε+δ)) := by
  let Z := seen G (c+1)
  let S (i : I) := sites Z (a i).V (a i).P
  let p (i : I) (σ : (a i).Site) := siteMass Z (a i).P σ
  let J := Σ i, ↥(S i)
  let q (u : J) := α u.1 * p u.1 u.2.val
  let B (u : J) := entry u.1 u.2
  let Ω (u v : J) := (a u.1).closePairs (a v.1) m D u.2.val v.2.val
  let Λ (u v : J) := (a u.1).farPairs (a v.1) m D u.2.val v.2.val
  let N : ℝ := (fibre Z).card
  have prob : ∑ u, q u = 1 := mix_mass S α p mass (fun i => (hs i).prob ht)
  have pos (u : J) : 0 ≤ q u := mul_nonneg (nn _) (siteMass_nn _ _ _)
  refine budget B q pos prob geom Ω Λ
    (fun u v => split _ _ u.2 v.2) (mix_le q pos prob _ (fun u => first u.1 u.2)) ?_ ?_
  · let kernel i j σ τ := if (a i).closePairs (a j) m D σ τ then F i j σ τ else 0
    let cost (u v : J) := if Ω u v then (B u).short (B v) else 0
    have eq (i j : I) (σ : S i) (τ : S j) :
        N*cost ⟨i,σ⟩ ⟨j,τ⟩ = kernel i j σ.val τ.val := by
      dsimp only [cost,Ω,B,kernel]
      rw [mul_ite,mul_zero]
      split
      · exact feq i j σ τ
      · rfl
    exact (mix_pair S α p kernel cost N eq).trans_le
      (mix_le α nn mass _ fun i => mix_le α nn mass _ (short i))
  let kernel i j σ τ := if (a i).farPairs (a j) m D σ τ then L i j σ τ else 0
  let cost (u v : J) := if Λ u v then (B u).long (B v) else 0
  have eq (i j : I) (σ : S i) (τ : S j) :
      N*cost ⟨i,σ⟩ ⟨j,τ⟩ = kernel i j σ.val τ.val := by
    dsimp only [cost,Λ,B,kernel]
    rw [mul_ite,mul_zero]
    split
    · exact leq i j σ τ
    · rfl
  exact (mix_pair S α p kernel cost N eq).trans_le (mix_le α nn mass _ long)

#print axioms trial_budget
end Transition

end Response.Zigzag.Replica.FibreRepair
