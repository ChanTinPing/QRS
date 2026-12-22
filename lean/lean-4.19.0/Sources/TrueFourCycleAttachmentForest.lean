module

public import Mathlib.Data.Finset.Card
@[expose] public section

/-! Nearest retained ancestor makes the off-core ownership
partition canonical. Every birth face with one retained child has
both its children and its parent retained. Other birth faces lie
in one and the same nearest-core branch. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {V : Type*} [DecidableEq V]

structure RootedBoundaryForest (V : Type*) where
  nodes : Finset V
  core : Finset V
  coreIn : core ⊆ nodes
  rank : V → ℕ
  parent : V → Option V
  rooted : ∀ v ∈ nodes, parent v = none → v ∈ core
  older : ∀ v ∈ nodes, ∀ p, parent v = some p → p ∈ nodes ∧ rank p < rank v
  upCore : ∀ v ∈ core, ∀ p, parent v = some p → p ∈ core

def RootedBoundaryForest.ownerAt (F : RootedBoundaryForest V) (fuel : ℕ) (v : V) : V :=
  if v ∈ F.core then v else
    match fuel with
    | 0 => v
    | k+1 => match F.parent v with
      | none => v
      | some p => F.ownerAt k p

theorem RootedBoundaryForest.ownerAt_independent (F : RootedBoundaryForest V)
    (k : ℕ) : ∀ v ∈ F.nodes, F.rank v ≤ k → ∀ l, k ≤ l → F.ownerAt k v = F.ownerAt l v := by
  induction k with
  | zero =>
    intro v hv hr l _
    have hRoot : F.parent v = none := by
      cases hp : F.parent v with
      | none => rfl
      | some p => have hh := (F.older v hv p hp).2; omega
    have hMem := F.rooted v hv hRoot
    cases l <;> simp [RootedBoundaryForest.ownerAt,hMem]
  | succ k ih =>
    intro v hv hr l hl
    by_cases hvK : v ∈ F.core
    · cases l <;> simp [RootedBoundaryForest.ownerAt,hvK]
    · cases l with
      | zero => omega
      | succ l =>
        cases hp : F.parent v with
        | none => exact (hvK (F.rooted v hv hp)).elim
        | some p =>
          obtain ⟨hpN,hpR⟩ := F.older v hv p hp
          simp only [RootedBoundaryForest.ownerAt,hvK,ite_false,hp]
          exact ih p hpN (by omega) l (by omega)

def RootedBoundaryForest.nearestCore (F : RootedBoundaryForest V) (v : V) : V :=
  F.ownerAt (F.rank v) v

theorem RootedBoundaryForest.nearestCore_identity (F : RootedBoundaryForest V) {v : V}
    (h : v ∈ F.core) : F.nearestCore v = v := by
  unfold RootedBoundaryForest.nearestCore
  cases F.rank v <;> simp [RootedBoundaryForest.ownerAt,h]

theorem RootedBoundaryForest.nearestCore_parent (F : RootedBoundaryForest V)
    {v p : V} (hv : v ∈ F.nodes) (hn : v ∉ F.core) (hp : F.parent v = some p) :
    F.nearestCore v = F.nearestCore p := by
  obtain ⟨hpN,hpR⟩ := F.older v hv p hp
  rcases h : F.rank v with _ | k
  · omega
  · unfold RootedBoundaryForest.nearestCore
    rw [h]
    simp only [RootedBoundaryForest.ownerAt,hn,ite_false,hp]
    exact (F.ownerAt_independent (F.rank p) p hpN le_rfl k (by omega)).symm

theorem RootedBoundaryForest.nearestCore_mem (F : RootedBoundaryForest V) :
    ∀ v ∈ F.nodes, F.nearestCore v ∈ F.core := by
  intro v hv
  induction h : F.rank v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hK : v ∈ F.core
    · exact (F.nearestCore_identity hK).symm ▸ hK
    · cases hp : F.parent v with
      | none => exact (hK (F.rooted v hv hp)).elim
      | some p =>
        rw [F.nearestCore_parent hv hK hp]
        obtain ⟨hpN,hpR⟩ := F.older v hv p hp
        exact ih (F.rank p) (hpR.trans_le h.le) p hpN rfl

theorem RootedBoundaryForest.sibling_face_clean (F : RootedBoundaryForest V)
    (p e₀ e₁ : V) (h₀ : e₀ ∈ F.nodes) (h₁ : e₁ ∈ F.nodes)
    (hp₀ : F.parent e₀ = some p) (hp₁ : F.parent e₁ = some p)
    (hTwin : e₀ ∈ F.core ↔ e₁ ∈ F.core) :
    ({p,e₀,e₁} : Finset V) ⊆ F.core ∨
      ∀ v ∈ ({p,e₀,e₁} : Finset V), F.nearestCore v = F.nearestCore p := by
  by_cases h : e₀ ∈ F.core
  · left
    have hp := F.upCore e₀ h p hp₀
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hp
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact h
    obtain rfl := Finset.mem_singleton.mp hv
    exact hTwin.mp h
  · right
    have hN : e₁ ∉ F.core := fun hh => h (hTwin.mpr hh)
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · rfl
    · exact F.nearestCore_parent h₀ h hp₀
    · exact F.nearestCore_parent h₁ hN hp₁

end
end JSP960.TrueFourCycle
