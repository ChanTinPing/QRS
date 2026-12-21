module

public import ZigzagTransPrices
@[expose] public section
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


def Degree (H : ER.Edges n) (d : ℝ) :=
  ∀ x, ((H.filter fun e => x ∈ ends e).card:ℝ) ≤ d

theorem Degree.mono {d : ℝ} (h : Degree H d) (sub : E ⊆ H) : Degree E d :=
  fun x => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (h x)

theorem total_touched {d : ℝ} (h : Degree H d) (S : Block n) :
    ((H.filter fun e => ¬Disjoint (ends e) S).card:ℝ) ≤ S.card*d := by
  have sub : H.filter (fun e => ¬Disjoint (ends e) S) ⊆
      S.biUnion (fun x => H.filter fun e => x ∈ ends e) := by
    intro e he
    obtain ⟨he,hn⟩ := mem_filter.mp he
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨x,hy,mem_filter.mpr ⟨he,hx⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => h x

def markCost (P : Finset (Block n)) (b m : ℕ) (S : Block n) (H : ER.Edges n) (d : ℝ) :=
  (H.card:ℝ)*(2*(internal P).card/(m:ℝ)^2) + S.card*d*((b:ℝ)/m)

theorem total_markCost (hp : P ∈ parts V b k) (τ : Equiv.Perm V) (hv : H ⊆ inside V)
    (hs : Disjoint H (inside S)) {d : ℝ} (h : Degree H d) (m : ℕ) :
    ∑ D : P, colCharge S τ H D.val m ≤ markCost P b m S H d := by
  rw [total_columns,markCost,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (total_touched h S) (by positivity)))
  rw [← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  by_cases hd : Disjoint (ends e) S
  · rw [ite_eq_right (not_not.mpr hd),add_zero,untouched hp τ (hv he) hd]
  rw [ite_eq_left hd]
  exact (touched hp τ (hv he) hd (disjoint_left.mp hs he) m).trans
    (le_add_of_nonneg_left (by positivity))

theorem contained (hp : P ∈ parts V b k) : internal P ⊆ inside V := by
  intro e he
  obtain ⟨D,hd,h⟩ := mem_biUnion.mp he
  exact Cover.mono_inside (mem_powerset.mp (mem_filter.mp
    (mem_powerset.mp (mem_filter.mp hp).1 hd)).1) h

theorem fixed_inside (fix : fixedSlots V S τ σ) (P : Finset (Block n))
    {e : Pair n} (he : e ∈ inside S) :
    e ∈ internal (rename σ.symm P) ↔ e ∈ internal (rename τ.symm P) := by
  have hh (ρ : Equiv.Perm V) : e ∈ internal (rename ρ.symm P) ↔
      ∃ D ∈ P, allow ρ D (ends e) := by
    constructor
    · intro h
      obtain ⟨A,ha,h⟩ := mem_biUnion.mp h
      obtain ⟨D,hd,rfl⟩ := mem_image.mp ha
      exact ⟨D,hd,(allows _ _ _).mpr (end_sub h)⟩
    rintro ⟨D,hd,h⟩
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hd,
      Cover.mono_inside ((allows _ _ _).mp h) (end_inside (inside_subset _ he))⟩
  rw [hh,hh]
  have eq (D : Block n) : allow σ D (ends e) ↔ allow τ D (ends e) := by
    exact ⟨fun h x hx => (fix x (end_sub he hx)) ▸ h x hx,
      fun h x hx => by rw [fix x (end_sub he hx)]; exact h x hx⟩
  simp_rw [eq]

def opened (V S : Block n) (H : ER.Edges n) := (H ∩ inside V) \ inside S

def exposed (P : Finset (Block n)) (S : Block n) (H : ER.Edges n) :=
  (internal P ∩ H ∩ inside S).card

theorem exposure_count (hp : P ∈ parts V b k) (fix : fixedSlots V S τ σ) (H : ER.Edges n) :
    (internal (rename σ.symm P) ∩ H).card =
      (internal (rename σ.symm P) ∩ opened V S H).card + exposed (rename τ.symm P) S H := by
  have hsub := contained (Slots.legal σ.symm hp)
  have eq : internal (rename σ.symm P) ∩ opened V S H =
      (internal (rename σ.symm P) ∩ H) \ inside S := by
    ext e
    simp only [opened,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.1⟩,h.2.2⟩,fun h => ⟨h.1.1,⟨h.1.2,hsub h.1.1⟩,h.2⟩⟩
  have e : internal (rename τ.symm P) ∩ H ∩ inside S =
      internal (rename σ.symm P) ∩ H ∩ inside S := by
    ext e
    simp only [mem_inter]
    by_cases he : e ∈ inside S
    · rw [fixed_inside fix P he]
    simp [he]
  rw [eq,exposed,e,card_sdiff_add_card_inter]
#print axioms exposure_count

end Response.Zigzag.Replica.FibreRepair.Transition
end
