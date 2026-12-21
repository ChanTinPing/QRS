module

public import ZigzagTransUpperWindow
public import ZigzagPlacementMoment
@[expose] public section

/-! A weighted cylinder estimate, valid for any nonnegative
statistic determined by the assignment on a small set S. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}


def weight (H : ER.Edges n) (P : Finset (Block n)) (σ : Equiv.Perm V) :=
  (2:ℝ)^(internal (rename σ.symm P) ∩ H).card

def weighted (V : Block n) (P : Finset (Block n)) (H : ER.Edges n) (f : Equiv.Perm V → ℝ) :=
  ∑ σ ∈ good V P H (holeLimit n), weight H P σ * f σ

theorem cylinder (w : Wide n) (p : Placement V P H b k)
    (hs : S ⊆ V) (sz : (S.card:ℝ) ≤ (n:ℝ)^(0.45:ℝ))
    (f : Equiv.Perm V → ℝ) (nf : ∀ σ, 0 ≤ f σ)
    (fixed : ∀ τ σ, fixedSlots V S τ σ → f σ = f τ) :
    weighted V P H f ≤ exp (mean V P H+overhead n b) *
      ∑ σ, (2:ℝ)^exposed (rename σ.symm P) S H * f σ := by
  let Ω := good V P H (holeLimit n)
  let N : ℝ := (V.card-S.card).factorial
  let C := exp (mean V P H+overhead n b)
  have hN : 0 < N := by unfold N; positivity
  have one (τ : Equiv.Perm V) :
      (∑ σ ∈ Ω, if fixedSlots V S τ σ then weight H P σ * f σ else 0) ≤
        N*(C*((2:ℝ)^exposed (rename τ.symm P) S H * f τ)) := by
    let B := Ω.filter (fixedSlots V S τ)
    have eq : (∑ σ ∈ B, weight H P σ * f σ) = (∑ σ ∈ B, weight H P σ)*f τ := by
      rw [sum_mul]
      exact sum_congr rfl fun σ h => by rw [fixed τ σ (mem_filter.mp h).2]
    rw [← sum_filter,eq]
    have hb := complete_bound w p hs sz τ B (fun _ h => (mem_filter.mp h).2)
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
    exact (mul_le_mul_of_nonneg_right hb (nf _)).trans_eq (by simp only [N,C,mul_assoc])
  have h := sum_le_sum (s := univ) (fun τ _ => one τ)
  rw [sum_comm,← mul_sum,← mul_sum] at h
  refine le_of_mul_le_mul_left (le_trans ?_ h) hN
  unfold weighted
  rw [mul_sum]
  apply sum_le_sum
  intro σ _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have eq : univ.filter (fun τ => fixedSlots V S τ σ) = univ.filter (fixedSlots V S σ) := by
    ext τ
    rw [mem_filter,mem_filter]
    exact and_congr_right fun _ => ⟨fun h x hx => (h x hx).symm,fun h x hx => (h x hx).symm⟩
  rw [eq,fixed_count hs]

def patchInside (U : Block n) (P : Finset (Block n)) (σ : Equiv.Perm V) :=
  internal (rename σ.symm P) ∩ inside U

theorem patch_fixed (hp : P ∈ parts V b k) {U : Block n}
    (h : fixedSlots V (U ∩ V) τ σ) : patchInside U P σ = patchInside U P τ := by
  ext e
  simp only [patchInside,mem_inter]
  have hs (ξ : Equiv.Perm V) (he : e ∈ internal (rename ξ.symm P)) (hu : e ∈ inside U) :
      e ∈ inside (U ∩ V) := by
    rw [inside_inter]
    exact mem_inter.mpr ⟨hu,contained (Slots.legal ξ.symm hp) he⟩
  exact ⟨fun a => ⟨(fixed_inside h P (hs σ a.1 a.2)).mp a.1,a.2⟩,
    fun a => ⟨(fixed_inside h P (hs τ a.1 a.2)).mpr a.1,a.2⟩⟩

theorem patch_count (hp : P ∈ parts V b k) (U : Block n) (σ : Equiv.Perm V) (H : ER.Edges n) :
    (patchInside U P σ \ H).card + exposed (rename σ.symm P) (U ∩ V) H = internalCount U P σ := by
  have sub := contained (Slots.legal σ.symm hp)
  have e : internal (rename σ.symm P) ∩ H ∩ inside (U ∩ V) = patchInside U P σ ∩ H := by
    ext e
    rw [inside_inter]
    simp only [patchInside,mem_inter]
    exact ⟨fun a => ⟨⟨a.1.1,a.2.1⟩,a.1.2⟩,fun a => ⟨⟨a.1.1,a.2⟩,a.1.2,sub a.1.1⟩⟩
  rw [exposed,e,card_sdiff_add_card_inter]
  rfl
#print axioms cylinder

end Response.Zigzag.Replica.FibreRepair.Transition
end
