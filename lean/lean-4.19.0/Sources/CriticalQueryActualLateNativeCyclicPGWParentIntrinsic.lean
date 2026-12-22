module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWDecorated
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open scoped Classical

/-- Intrinsic distance to a common core. No graph-metric machinery is
needed: follow the strictly lower neighbor in one model and apply the
edge-Lipschitz bound from the other. -/
theorem native_pgw_height_le_of_common_roots {V : Type*} (G : SimpleGraph V)
    (h₁ h₂ : V→ℕ)
    (hRoots : ∀ x,h₁ x=0→h₂ x=0)
    (hDown : ∀ x,0<h₁ x→∃ y,G.Adj x y ∧ h₁ x=h₁ y+1)
    (hLip : ∀ x y,G.Adj x y→h₂ x≤h₂ y+1) (x : V) :
    h₂ x≤h₁ x := by
  induction hx : h₁ x using Nat.strong_induction_on generalizing x with
  | ind a ih =>
    by_cases h0 : a=0
    · rw [←hx] at h0
      exact Nat.le_of_eq ((hRoots x h0).trans (h0.symm.trans hx))
    · have hh : 0<h₁ x := by omega
      obtain ⟨y,hxy,hy⟩ := hDown x hh
      have hLt : h₁ y<a := by omega
      have hB := ih _ hLt y rfl
      have hE := hLip x y hxy
      omega

theorem native_pgw_intrinsic_height_and_parent {V : Type*} (G : SimpleGraph V)
    (h₁ h₂ : V→ℕ) (p₁ p₂ : V→V)
    (hRoots : ∀ x,h₁ x=0↔h₂ x=0)
    (hDown₁ : ∀ x,0<h₁ x→G.Adj x (p₁ x) ∧ h₁ x=h₁ (p₁ x)+1)
    (hDown₂ : ∀ x,0<h₂ x→G.Adj x (p₂ x) ∧ h₂ x=h₂ (p₂ x)+1)
    (hLip₁ : ∀ x y,G.Adj x y→h₁ x≤h₁ y+1)
    (hLip₂ : ∀ x y,G.Adj x y→h₂ x≤h₂ y+1)
    (hUnique₁ : ∀ x y,G.Adj x y→h₁ y<h₁ x→y=p₁ x) :
    h₁=h₂ ∧ ∀ x,0<h₁ x→p₁ x=p₂ x := by
  have he : h₁=h₂ := by
    funext x
    refine le_antisymm ?_ ?_
    · exact native_pgw_height_le_of_common_roots G h₂ h₁ (fun x=>(hRoots x).2)
        (fun x hx=>⟨p₂ x,hDown₂ x hx⟩) hLip₁ x
    · exact native_pgw_height_le_of_common_roots G h₁ h₂ (fun x=>(hRoots x).1)
        (fun x hx=>⟨p₁ x,hDown₁ x hx⟩) hLip₂ x
  refine ⟨he,?_⟩
  intro x hx
  have hd := hDown₂ x (he ▸ hx)
  apply (hUnique₁ x (p₂ x) hd.1 _).symm
  rw [he,hd.2]
  exact Nat.lt_add_one _

#print axioms native_pgw_intrinsic_height_and_parent
end JSP960.CriticalQuery.FixedSample

