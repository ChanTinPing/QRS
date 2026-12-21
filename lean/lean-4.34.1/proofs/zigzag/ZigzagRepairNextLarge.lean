module

public import ZigzagRepairNextPowerset
public import ZigzagRepairNextCombined
@[expose] public section

/-! A fixed first placement and arbitrary second residue. The only
geometric dependence on the residues is through the size of U minus V. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {U V : Block n} {P Q T : Finset (Block n)} {upper : Bool}
variable {g m H : ℕ} {D : ℝ}

def surcharge (P Q : Finset (Block n)) (H : ℕ) :=
  (2:ℝ)^(min H (P \ (P ∩ Q)).card)

def largeBound (P : Finset (Block n)) (b H : ℕ) (D d : ℝ) :=
  (P.card+1:ℝ) * exp (slotExponent b D) * longFactor P b H d

theorem moved_sub (qv : ∀ A ∈ Q, A ⊆ V) (σ : Equiv.Perm V) :
    ∀ A ∈ rename σ Q, A ⊆ V := by
  intro A hA a ha
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact Slots.stable σ (qv _ hB hz)

theorem outside_common (p : Shape P b g) (tp : T ⊆ P)
    (pv : ∀ A ∈ P, A ⊆ U) (su : U.card = points P) (sv : T.biUnion id ⊆ V) :
    (U \ V).card ≤ points (P \ T) := by
  have sub : T.biUnion id ⊆ U ∩ V := subset_inter
    (biUnion_subset.mpr fun _ ha => pv _ (tp ha)) sv
  have h := card_le_card sub
  rw [←points_eq (p.sub tp).dis] at h
  have eq := card_sdiff_add_card_inter U V
  have e := points_split tp
  omega

set_option maxHeartbeats 1200000 in
theorem large_sum
    (p : Shape P b g) (q : Shape Q b g) (w : SlotScale b m D)
    (pr : Profile P b upper) (wide : Wide b (points P))
    (pv : ∀ A ∈ P, A ⊆ U) (qv : ∀ A ∈ Q, A ⊆ V)
    (su : U.card = points P) (sv : V.card = points P)
    (eq : ∀ i, (classes P i).card = (classes Q i).card)
    (Ω : Finset (Equiv.Perm V))
    (ok : ∀ σ ∈ Ω, Separated P (rename σ.symm Q) m D)
    (large : ∀ σ ∈ Ω, (points P:ℝ) ≤ 16*b*(shared P (rename σ.symm Q)).card)
    (W : Equiv.Perm V → ℝ) (cost : ∀ σ ∈ Ω, W σ ≤ surcharge P (rename σ.symm Q) H) :
    (∑ σ ∈ Ω, W σ * (2:ℝ)^(internal P ∩ internal (rename σ.symm Q)).card) ≤
      V.card.factorial * largeBound P b H D (U \ V).card := by
  let f (σ : Equiv.Perm V) := P ∩ rename σ.symm Q
  let Z (σ : Equiv.Perm V) := (2:ℝ)^(internal P ∩ internal (rename σ.symm Q)).card
  let K := exp (slotExponent b D) * (V.card.factorial:ℝ)
  let L := longFactor P b H (U \ V).card
  have kn : 0 ≤ K := by unfold K; positivity
  have ln : 0 ≤ L := (longFactor_pos _ _ _ _).le
  have h (T : Finset (Block n)) (tp : T ⊆ P) (ht : (Ω.filter (fun σ => f σ = T)).Nonempty) :
      (P.card.choose T.card:ℝ) * (∑ σ ∈ Ω.filter (fun σ => f σ = T), W σ * Z σ) ≤ K*L := by
    let A := Ω.filter (fun σ => f σ = T)
    obtain ⟨τ,hτ⟩ := ht
    obtain ⟨mem,e⟩ := mem_filter.mp hτ
    have tv : T.biUnion id ⊆ V := by
      rw [←e]
      exact biUnion_subset.mpr fun B hb => moved_sub qv τ.symm B (mem_inter.mp hb).2
    have dist := outside_common p tp pv su tv
    have long : (points P:ℝ) ≤ 16*b*points T := by
      rw [points_eq (p.sub tp).dis,←e]
      exact large τ mem
    have con := pr.combined wide tp long (Nat.cast_le.mpr dist) H
    have s := large_extraction p q w qv tp tv A (fun _ ha => (mem_filter.mp ha).2)
      (fun σ ha => ok σ (mem_filter.mp ha).1)
    rw [sv,extraction_ratio p.dis tp eq] at s
    let M := (2:ℝ)^(min H (P \ T).card)
    have u (σ : Equiv.Perm V) (hσ : σ ∈ A) : W σ * Z σ ≤ M * Z σ := by
      refine mul_le_mul_of_nonneg_right ((cost σ (mem_filter.mp hσ).1).trans_eq ?_) (by unfold Z; positivity)
      change (2:ℝ)^(min H (P \ f σ).card) = M
      rw [(mem_filter.mp hσ).2]
    have z := sum_le_sum u
    rw [← mul_sum] at z
    have k : (∑ σ ∈ A, Z σ) ≤ K * (expectedPartitions b (P \ T) / expectedPartitions b P) := by
      unfold K
      rw [sv]
      exact s
    refine (mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left k
      (by unfold M; positivity))) (by positivity : 0 ≤ (P.card.choose T.card:ℝ))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left con kn)
    unfold M
    exact le_of_eq (by ring)
  refine (sum_extractions P Ω f (fun _ _ => inter_subset_left) (fun σ => W σ * Z σ)
    (mul_nonneg kn ln) h).trans_eq ?_
  unfold K L largeBound
  ring

#print axioms large_sum
end Witness

end Response.Zigzag.Replica.FibreRepair
