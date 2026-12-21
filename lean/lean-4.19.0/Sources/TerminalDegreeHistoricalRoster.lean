module

public import BookJointSurvivalGeometry
public import TerminalDegreeAdaptiveUniformGate
@[expose] public section

/-! Deterministic roster and finite stop ledger for the sequential degree
experiment. The labels include all eager reads, not only accepted or
entered triangles. Aborted rows only reduce the same deterministic cap. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def degreeOldLabels (xs : List Offer) : Finset ℕ :=
  xs.toFinset.biUnion faceVerts

theorem degree_old_labels_card (xs : List Offer) :
    (degreeOldLabels xs).card≤3*xs.length := by
  classical
  unfold degreeOldLabels
  calc
    _≤∑ x∈xs.toFinset,(faceVerts x).card := card_biUnion_le
    _=3*xs.toFinset.card := by simp [faceVerts_card,mul_comm]
    _≤3*xs.length := Nat.mul_le_mul_left _ (List.toFinset_card_le xs)

theorem degree_old_labels_contains_eager_type (xs : List Offer) (a : Offer)
    (ha : a∈xs) : faceVerts a⊆degreeOldLabels xs := by
  classical
  intro v hv
  exact mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr ha,hv⟩

theorem degree_read_batches_count (rows : List (List Offer)) (C : ℕ)
    (hC : ∀ row∈rows, row.length≤C) : rows.flatten.length≤rows.length*C := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have h₁ := hC row List.mem_cons_self
    have h₂ := ih (fun q hq=>hC q (List.mem_cons_of_mem _ hq))
    simp only [List.flatten_cons,List.length_append,List.length_cons, Nat.add_mul,one_mul]
    omega

theorem degree_history_roster_bound (trials : List (List (List Offer))) (D R C : ℕ)
    (hR : trials.length≤R)
    (hC : ∀ trial∈trials,trial.length≤C)
    (hD : ∀ trial∈trials,∀ row∈trial,row.length≤4*D) :
    (degreeOldLabels (trials.map List.flatten).flatten).card≤3*R*C*(4*D) := by
  have hs : ∀ row∈trials.map List.flatten,row.length≤C*(4*D) := by
    intro row hr
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hr
    exact (degree_read_batches_count a _ (hD a ha)).trans (Nat.mul_le_mul_right _ (hC a ha))
  have hh := degree_read_batches_count (trials.map List.flatten) _ hs
  simp only [List.length_map] at hh
  calc
    _≤3*(trials.map List.flatten).flatten.length := degree_old_labels_card _
    _≤3*(trials.length*(C*(4*D))) := Nat.mul_le_mul_left _ hh
    _≤3*(R*(C*(4*D))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hR)
    _=_:=by ring

/-- Charge a marked label only at first occurrence; its union bound
is uniform over the fixed historical roster, however that roster arose. -/
theorem degree_abort_three_costs {A : Type*} [Fintype A]
    (P : FiniteLaw A) (H : Finset ℕ) (internal cap abort : A→Prop) (hit : ℕ→A→Prop)
    (hcover : ∀ x,abort x→internal x ∨ cap x ∨ ∃ a∈H,hit a x)
    (eI eC eL : ℝ) (hI : probability P internal≤eI) (hC : probability P cap≤eC)
    (hH : ∀ v∈H, probability P (hit v)≤eL) :
    probability P abort≤eI+eC+(H.card:ℝ)*eL := by
  classical
  have hT : probability P (fun x=>∃ v : H,hit v.1 x)≤(H.card:ℝ)*eL := by
    calc
      _≤∑ v : H,probability P (hit v.1) := degree_probability_exist_le P _
      _≤∑ _v : H,eL := sum_le_sum (fun v _=>hH v.1 v.2)
      _=_ := by simp [nsmul_eq_mul]
  refine (probability_mono P _ _ hcover).trans ?_
  refine (probability_union_le P internal _).trans ?_
  have hEq : (fun x=>cap x ∨ ∃ a∈H,hit a x)=(fun x=>cap x ∨ ∃ a : H,hit a.1 x) := by
    funext x
    apply propext
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨i,hi⟩,h⟩
    · rintro (h | ⟨i,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i.1,i.2,h⟩
  rw [hEq]
  have hb := probability_union_le P cap (fun x=>∃ a : H,hit a.1 x)
  linarith

#print axioms degree_history_roster_bound
#print axioms degree_abort_three_costs
end
end JSP960.TerminalDegreeAdaptive
