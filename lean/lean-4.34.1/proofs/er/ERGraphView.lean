module

public import ERRequestGraph
@[expose] public section

/-! The simple graph relation and the displayed set of socket pairs
determine each other. -/
noncomputable section
namespace Response.ERLower.PortPool
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open scoped Classical Topology

variable {m h : ℕ}

def toGraph (p : ObservedPairs m h) : Graph (Slots m) := fun x y => {x,y} ∈ p.val

theorem toGraph_inj : Function.Injective (toGraph (m:=m) (h:=h)) := by
  have sub (p q : ObservedPairs m h) (e : toGraph p = toGraph q) : p.val ⊆ q.val := by
    intro u hu
    obtain ⟨g,hg⟩ := p.property
    rw [← hg] at hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    change toGraph q _ _
    rw [← e]
    unfold toGraph
    rw [← hg]
    exact mem_image_of_mem _ hi
  exact fun p q e => Subtype.ext (Subset.antisymm (sub p q e) (sub q p e.symm))

variable {A : Type} {rev : A → A} {tag : Slots m → A} {a : Fin (m-h) → A}

theorem order_graph (hr : Function.Involutive rev) (d : BlankOrder rev tag a) :
    toGraph (forgetOrder h rev tag a d) = (sewBlank hr d).adj := by
  funext x y
  apply propext
  change {x,y} ∈ edges h rev tag a d ↔
    (False ∨ ∃ j b, d.old (j,b) = x ∧ d.old (j,!b) = y)
  simp only [edges,mem_image,mem_univ,true_and,false_or]
  constructor
  · rintro ⟨j,e⟩
    have ne : d.old (j,false) ≠ d.old (j,true) := fun he => by
      have := d.inj he
      simp at this
    have u : d.old (j,false) ∈ ({x,y} : Finset (Slots m)) := by rw [← e]; simp
    have v : d.old (j,true) ∈ ({x,y} : Finset (Slots m)) := by rw [← e]; simp
    simp only [mem_insert,mem_singleton] at u v
    rcases u with h₁|h₁ <;> rcases v with h₂|h₂
    · exact (ne (h₁.trans h₂.symm)).elim
    · exact ⟨j,false,h₁,h₂⟩
    · exact ⟨j,true,h₂,h₁⟩
    · exact (ne (h₁.trans h₂.symm)).elim
  rintro ⟨j,b,rfl,rfl⟩
  refine ⟨j,?_⟩
  cases b
  · rfl
  · exact Finset.pair_comm _ _

end Response.ERLower.PortPool
