module

public import SATEnergyPortTruth
@[expose] public section

/-! Accounting by a finite list of marked public records.
For a fixed row all active marks are a subfamily of its positions. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory
namespace Response.SATModel.ReverseReport.PortHead
variable {X : Type} [Fintype X]

theorem row_bound (t : PublicType) (U : Finset Name) (H : Name → ℝ)
    (hn : ∀ i : Fin t.1, 0 ≤ H ⟨t,i⟩) :
    (∑ z ∈ U, if t = z.1 then H z else 0) ≤ ∑ i : Fin t.1, H ⟨t,i⟩ := by
  let r : Fin t.1 ↪ Name := ⟨fun i => ⟨t,i⟩,fun i j h => by simpa using h⟩
  rw [← sum_filter]
  have h : (U.filter fun z => t=z.1) ⊆ univ.map r := by
    rintro ⟨t',i⟩ ht
    have e : t=t' := (mem_filter.mp ht).2
    subst t'
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg h ?_).trans_eq (sum_map _ r H)
  intro z hz _
  obtain ⟨i,_,rfl⟩ := mem_map.mp hz
  exact hn i

abbrev Group (t : X → PublicType) (a : PublicType) := {x : X // t x = a}

theorem family_bound (t : X → PublicType) (U : Finset Name) (H : Name → ℝ)
    (hn : ∀ x : X, ∀ i : Fin (t x).1, 0 ≤ H ⟨t x,i⟩) :
    (∑ z ∈ U, Fintype.card (Group t z.1) * H z) ≤
      ∑ x : X,∑ i : Fin (t x).1,H ⟨t x,i⟩ := by
  have he (z : Name) : Fintype.card (Group t z.1) * H z =
      ∑ x,if t x=z.1 then H z else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_subtype]
  simp_rw [he]
  rw [sum_comm]
  exact sum_le_sum fun x _ => row_bound (t x) U H (hn x)

variable {A : Type}

def table (t : X → PublicType) (w : ∀ x : X, Fin (t x).1 → A)
    (a : PublicType) (y : Group t a) (k : Fin a.1) : A :=
  w y.val (finCongr (congrArg Sigma.fst y.property).symm k)

omit [Fintype X] in
theorem table_eq (t : X → PublicType) (w : ∀ x : X, Fin (t x).1 → A)
    (a : PublicType) (y : Group t a) :
    (⟨(t y.val).1,w y.val⟩ : Σ n,Fin n → A) = ⟨a.1,table t w a y⟩ := by
  rcases y with ⟨x,h⟩
  subst a
  rfl

#print axioms family_bound
end Response.SATModel.ReverseReport.PortHead
