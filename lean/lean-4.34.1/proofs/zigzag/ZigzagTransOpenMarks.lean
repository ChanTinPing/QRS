module

public import ZigzagTransMarks
public import ZigzagTransCoordinate
@[expose] public section

/-! Split off the internal holes wholly exposed by a partial
assignment. The remaining marks have either one or two free ends. -/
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


def freeEnds (V S : Block n) : Option (Pair n) → Block n
  | none => ∅
  | some e => (ends e \ S) ∩ V

def available (S : Block n) (τ : Equiv.Perm V) (H : ER.Edges n) (D : Block n) :=
  H.filter fun e => allow τ D (ends e ∩ S)

def choices (S : Block n) (τ : Equiv.Perm V) (H : ER.Edges n) (D : Block n) :=
  insert none ((available S τ H D).image some)

theorem free_sub (V S : Block n) (j : Option (Pair n)) : freeEnds V S j ⊆ V := by
  cases j with
  | none => exact empty_subset _
  | some _ => exact inter_subset_right

theorem free_disjoint (V S : Block n) (j : Option (Pair n)) : Disjoint S (freeEnds V S j) := by
  cases j with
  | none => exact disjoint_empty_right _
  | some _ => exact disjoint_sdiff_self_right.mono_right inter_subset_left

theorem allow_free (fix : fixedSlots V S τ σ) {e : Pair n} (he : e ∈ inside V) (D : Block n) :
    allow τ D (ends e ∩ S) ∧ allow σ D (freeEnds V S (some e)) ↔
      e ∈ inside (D.image (move σ.symm)) := by
  have hh : e ∈ inside (D.image (move σ.symm)) ↔ allow σ D (ends e) := by
    rw [allows]
    exact ⟨end_sub,fun h => Cover.mono_inside h (end_inside (inside_subset _ he))⟩
  rw [hh]
  constructor
  · rintro ⟨hs,hr⟩ x hx
    by_cases h : x ∈ S
    · rw [fix x h]
      exact hs x (mem_inter.mpr ⟨hx,h⟩)
    exact hr x (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,end_sub he hx⟩)
  intro h
  refine ⟨fun x hx => ?_,fun x hx => h x (mem_sdiff.mp (mem_inter.mp hx).1).1⟩
  rw [← fix x (mem_inter.mp hx).2]
  exact h x (mem_inter.mp hx).1

theorem marked_count (fix : fixedSlots V S τ σ) (hv : H ⊆ inside V) (D : Block n) :
    markCount D (choices S τ H D) (freeEnds V S) σ =
    1 + ((inside (D.image (move σ.symm)) ∩ H).card:ℝ) := by
  have eq : (choices S τ H D).filter (fun j => allow σ D (freeEnds V S j)) =
      insert none ((inside (D.image (move σ.symm)) ∩ H).image some) := by
    ext j
    cases j with
    | none => rw [mem_filter]; simp [choices,allow,freeEnds]
    | some e =>
      simp only [choices,available,mem_filter,mem_insert,reduceCtorEq,mem_image,
        Option.some.injEq,mem_inter,exists_eq_right,false_or]
      constructor
      · rintro ⟨⟨h,a⟩,b⟩
        exact ⟨(allow_free fix (hv h) D).mp ⟨a,b⟩,h⟩
      rintro ⟨h,h'⟩
      exact ⟨⟨h',((allow_free fix (hv h') D).mpr h).1⟩,((allow_free fix (hv h') D).mpr h).2⟩
  rw [markCount,eq,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _),
    Nat.cast_add,Nat.cast_one,add_comm]

theorem choice_size (fix : fixedSlots V S τ σ) (hv : H ⊆ inside V) {j : Option (Pair n)}
    (hj : j ∈ choices S τ H D) (ha : allow σ D (freeEnds V S j)) :
    (freeEnds V S j).card ≤ 2*(inside (D.image (move σ.symm)) ∩ H).card := by
  rcases mem_insert.mp hj with h|h
  · simp [h,freeEnds]
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  obtain ⟨hh,ha'⟩ := mem_filter.mp he
  have inc := (allow_free fix (hv hh) D).mp ⟨ha',ha⟩
  have hc := card_pos.mpr (show (inside (D.image (move σ.symm)) ∩ H).Nonempty from
    ⟨e,mem_inter.mpr ⟨inc,hh⟩⟩)
  have hc' : (freeEnds V S (some e)).card ≤ 2 := (card_le_card
    (show freeEnds V S (some e) ⊆ ends e from inter_subset_left.trans sdiff_subset)).trans
    (end_size (inside_subset V (hv hh))).le
  omega
#print axioms marked_count

end Response.Zigzag.Replica.FibreRepair.Transition
end
