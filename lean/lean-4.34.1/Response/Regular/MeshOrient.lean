module

public import Response.Regular.MeshModel
public import Response.Regular.SplitAction
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot
open scoped Matrix Classical
noncomputable section
namespace Response.Regular.Mesh
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def orient (H : A → A → ℝ) (o : A) : Option (Dir H × Bool) → A × A
  | none => (o,o)
  | some (i,false) => edge H i
  | some (i,true) => (edge H i).swap

theorem orient_inj (H : A → A → ℝ) (o : A) : Function.Injective (orient H o) := by
  rintro (_|⟨i,b⟩) (_|⟨j,c⟩) h
  all_goals try cases b
  all_goals try cases c
  all_goals simp only [orient] at h
  · rfl
  · exact False.elim (edge_ne H j j (by rw [← h]; rfl))
  · exact False.elim (edge_ne H j j (by exact (Prod.swap_swap (edge H j)).symm.trans ((congrArg Prod.swap h).symm.trans h)))
  · exact False.elim (edge_ne H i i (by rw [h]; rfl))
  · exact False.elim (edge_ne H i i (by exact (Prod.swap_swap (edge H i)).symm.trans ((congrArg Prod.swap h).trans h.symm)))
  · rw [edge_inj H h]
  · exact False.elim (edge_ne H i j h)
  · exact False.elim (edge_ne H j i h.symm)
  · have e : edge H i = edge H j := by simpa using congrArg Prod.swap h
    rw [edge_inj H e]

include g in
theorem oriented_sum (sym : ∀ a b, H a b = H b a) (l : Lone H o)
    (F : A × A → ℝ) (off : ∀ a, H a.1 a.2 = 0 → F a = 0) :
    (∑ a, F a) = F (o,o) + ∑ i : Dir H, (F (edge H i) + F (edge H i).swap) := by
  have eq : (∑ a, F a) = ∑ a, F (orient H o a) := by
    rw [← sum_image (orient_inj H o).injOn]
    symm
    refine sum_subset (subset_univ _) ?_
    rintro ⟨a,b⟩ _ h
    apply off
    by_contra e
    apply h
    by_cases ne : (a,b) = (a,b).swap
    · have eq := congrArg Prod.fst ne
      change a = b at eq
      subst b
      have ha : a = o := Classical.byContradiction fun t => e (l.2 a t)
      subst a
      exact mem_image.mpr ⟨none,mem_univ _,rfl⟩
    have pos := (table_pos g.law (by positivity) (fun x => (g.pos x).le) a b).lt_of_ne (Ne.symm e)
    obtain ⟨i,h|h⟩ := edge_cover sym _ pos ne
    · exact mem_image.mpr ⟨some (i,false),mem_univ _,h⟩
    · exact mem_image.mpr ⟨some (i,true),mem_univ _,by rw [orient,h,Prod.swap_swap]⟩
  rw [eq,Fintype.sum_option,Fintype.sum_prod_type]
  simp [orient,add_comm]

end Response.Regular.Mesh
