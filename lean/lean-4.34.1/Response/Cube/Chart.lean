module

public import Response.Cube.DrawSlot
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

/-- The physical direction assigned to each independent slot is fixed
throughout one merge. The children use rows of width d-2. -/
structure Chart {d : ℕ} (X : Space) (W : Finset (Edge d)) (n m : ℕ) where
  dir : W → Fin m → Fin d
  proper : ∀ e i, dir e i ≠ e.val.val.1
  inj : ∀ e, Function.Injective (dir e)
  rows : W → X.Ω → (row (subtree d n) m).Ω

namespace Chart
variable {d m n B : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t : ℝ}

abbrev Loc (W : Finset (Edge d)) (m : ℕ) := W × Fin m

def event (a : Chart X W n m) (u : Loc W m) : EventSlot d := (u.1.val,a.dir u.1 u.2)

theorem event_inj (a : Chart X W n m) : Function.Injective a.event := by
  rintro ⟨e,i⟩ ⟨f,j⟩ eq
  have ef : e = f := Subtype.ext (congrArg Prod.fst eq)
  subst f
  exact Prod.ext rfl (a.inj e (congrArg Prod.snd eq))

def data (a : Chart X W n m) (z : X.Ω) (e : W) : RowData d n m :=
  ⟨a.rows e z,a.dir e⟩

def resources (a : Chart X W n m) :=
  ∑ e : W, ({⟨row (subtree d n) m,a.rows e⟩} : Multiset (Bundle X))

structure Fits (a : Chart X W n m) (s : Station M X t B) : Prop where
  known : W ⊆ s.K
  inside : ∀ e ∈ W, M.inside e
  openRows : ∀ u, s.pending (a.event u)
  excluded : ∀ e : W, ∀ k ≠ e.val.val.1, (∀ i, a.dir e i ≠ k) →
    ∃ f ∈ others e.val k, f ∈ s.K ∧ place s.ρ e.val < place s.ρ f

variable (a : Chart X W (n+1) m)

def slot (j : Loc W m) : Bundle.Slot X (young d n) := fun z => a.rows j.1 z j.2

def need (A : Finset (Loc W m)) := ∑ j ∈ A, Station.item (a.slot j)
def left (A : Finset (Loc W m)) := ∑ j ∈ A, Station.below (a.slot j)

theorem unpack {s : Station M X t B} {R : Multiset (Bundle X)}
    (supply : s.Stock (a.resources + R)) :
    s.Stock (a.need univ + R) := by
  let r := fun e : W => ({⟨row (subtree d (n+1)) m,a.rows e⟩} : Multiset (Bundle X))
  let y := fun e : W => ∑ i : Fin m, Station.item (a.slot (e,i))
  have split (U : Finset W) (V : Multiset (Bundle X))
      (h : s.Stock ((∑ e ∈ U, r e) + V)) : s.Stock ((∑ e ∈ U, y e) + V) := by
    induction U using Finset.induction_on generalizing V with
    | empty => simpa using h
    | @insert e U ne ih =>
      rw [sum_insert ne,add_assoc] at h ⊢
      rw [add_left_comm]
      apply ih
      rw [add_left_comm]
      exact Station.Stock.unpack (iid 3 (timed (young d n))) (a.rows e) h
  unfold need
  rw [Fintype.sum_prod_type]
  exact split univ R supply

end Chart
end Response.Cube
