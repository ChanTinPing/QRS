module

public import ZigzagRepairNextTrim
public import ZigzagRepairNextAlarm
@[expose] public section

/-! Recover geometric separation for every pair of matchings in the
actual retained menu, simultaneously over all batches. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {P Q : Menu n} {G : Graph n}

theorem listed_live {A : Block n} (a : A ∈ listed G b) : Disjoint G.val (inside A) := by
  rcases mem_union.mp a with t|t <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp t
  · exact (mem_filter.mp (mem_filter.mp hi).1).2
  exact (mem_filter.mp hi).2

theorem live (s : P ⊆ listed G b) : Disjoint G.val (internal P) := by
  refine disjoint_left.mpr fun e he h => ?_
  obtain ⟨A,ha,he'⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (listed_live (s ha)) he he'

theorem as_list (m : Match (listed G b) b P) : P ∈ lists n b P.card := by
  have sub : P ⊆ catalogue n b := by
    intro A ha
    have l := m.lo A ha
    have u := m.hi A ha
    apply mem_union.mpr
    rcases show A.card = b ∨ A.card = b+1 by omega with e|e
    · exact Or.inl (mem_powersetCard.mpr ⟨subset_univ _,e⟩)
    exact Or.inr (mem_powersetCard.mpr ⟨subset_univ _,e⟩)
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,rfl⟩,sub,m.dis,m.lo,m.hi,m.room⟩

theorem packing (hb : 5 ≤ b) (iso : Isolated G b) (h : G ∉ alarm n b) :
    Packing (listed G b) b := by
  intro P Q p q d eq pos
  by_contra! bad
  have a : crosses P Q := by
    intro A ha B hc
    exact iso.clean hb (p.sub ha) (q.sub hc)
      (fun e => disjoint_left.mp d ha (e.symm ▸ hc))
  have l : Q ∈ rivals P b P.card := by
    refine mem_filter.mpr ⟨by rw [eq]; exact as_list q,?_,a⟩
    unfold dense
    rw [←eq]
    exact bad
  have low : 1 ≤ signals G b P.card := by
    refine le_trans ?_ (single_le_sum (f:=fun R =>
      ∑ S ∈ rivals R b P.card, Zigzag.miss (internal R ∪ internal S) G)
      (fun _ _ => sum_nonneg fun _ _ => miss_nn _ _) (as_list p))
    refine le_trans ?_ (single_le_sum (f:=fun S => Zigzag.miss (internal P ∪ internal S) G)
      (fun _ _ => miss_nn _ _) l)
    rw [Zigzag.miss,ite_eq_left (disjoint_union_right.mpr ⟨live p.sub,live q.sub⟩)]
  have v : P.card ≤ n :=
    (le_mul_of_one_le_left (Nat.zero_le _) (by omega : 1 ≤ 16*(b+1))).trans p.room
  apply h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  refine le_trans ?_ (single_le_sum (f:=fun k => signals G b (k+1)) (fun _ _ => signals_nn _ _ _)
    (mem_range.mpr (by omega : P.card-1 < n)))
  rwa [Nat.sub_add_cancel pos]

#print axioms packing
end Distance

end Response.Zigzag.Replica.FibreRepair
