module

public import Response.Regular.SelfSupported
public import Response.Regular.ResidualStable
@[expose] public section

open Finset Equiv Response.ER.Warning Response.ER.Warning.Net Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C] {n : ℕ}

omit [DecidableEq V] in
theorem active_iff {φ : E × Bool ≃ V × Fin (n+1)} {σ : Perm (E × Bool)}
    {x : StarTape V C (n+1)} (ok : viable x) (pair : pairedTape φ σ x) (i) :
    (groupedNet φ σ).residual (outTape x) i ↔ i ∈ wilds x ∧ join x i ((groupedNet φ σ).rev i) := by
  have e := shared_eq pair i
  constructor
  · intro h
    refine ⟨wild_residual ok pair h,?_⟩
    rw [ite_eq_left h] at e
    unfold shared at e
    split at e
    · assumption
    · norm_num at e
  · rintro ⟨_,u⟩
    unfold shared at e
    unfold join at u
    unfold mates at e
    rw [ite_eq_left u] at e
    split at e
    · assumption
    · norm_num at e

omit [DecidableEq V] in
theorem degree (x : StarTape V C (n+1)) (v : V) :
    ((sockets Prod.fst (wilds x) v).card:ℝ) ≤ n+1 := by
  have sub : sockets Prod.fst (wilds x) v ⊆ univ.image (fun i : Fin (n+1) => (v,i)) := by
    intro a ha
    simp only [sockets,mem_filter] at ha
    exact mem_image.mpr ⟨a.2,mem_univ _,Prod.ext ha.2.symm rfl⟩
  have t := (card_le_card sub).trans card_image_le
  rw [card_univ,Fintype.card_fin] at t
  exact_mod_cast t

def misses {S : Type} (G : Net S V) (m : S → Option C) (J : ℕ) :=
  (∃ v, G.exposed m v) ∧ ¬ short G m J

variable [Fintype E] [DecidableEq E]

theorem cycle_bound (φ : E × Bool ≃ V × Fin (n+1)) (x : StarTape V C (n+1))
    (ok : viable x) (l : Light Prod.fst (join x) (wilds x) (size x)) {J : ℕ} (hj : 0 < J) :
    (((pairs φ x).filter fun σ => misses (groupedNet φ σ) (outTape x) J).card:ℝ) ≤
      (Fintype.card C * (4*((n:ℝ)+1)+4)/J) * (pairs φ x).card := by
  have top (i) : size x i ≤ Fintype.card C := Nat.cast_le.mpr (card_le_univ _)
  have t := (self φ x).cycle_mean Prod.fst (join x) (size_one ok) l top
    (by positivity) (by positivity) (degree x)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ t
  refine le_trans (sum_le_sum fun σ hw => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
  obtain ⟨a,⟨v,hv⟩,long⟩ := mem_filter.mp hw
  exact Nat.cast_le.mpr (cycle_lower (active_iff ok (mem_filter.mp a).2)
    (Twin.turns φ σ) hv long)

end Response.Regular.Residual
