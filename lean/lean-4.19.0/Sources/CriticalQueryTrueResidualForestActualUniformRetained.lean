module

public import CriticalQueryTrueResidualForestActualCubicRoot
public import CriticalQueryPhysicalUniformRank
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem drawn_order_finset_coordinate (k : ℕ) (w : Path (Option X) k) (x : X) :
    x∈drawnOrderFinset k w ↔ ∃ i : Fin k,pathEquiv (Option X) k w i=some x := by
  induction k with
  | zero => simp [drawnOrderFinset]
  | succ k ih =>
    obtain ⟨a,z⟩:=w
    change x∈a.elim (drawnOrderFinset k z) (fun y=>insert y (drawnOrderFinset k z)) ↔ _
    have he : (∃ i : Fin (k+1),pathEquiv (Option X) (k+1) (a,z) i=some x) ↔
        a=some x ∨ ∃ i : Fin k,pathEquiv (Option X) k z i=some x := by
      constructor
      · rintro ⟨i,hi⟩
        exact Fin.cases (fun h=>Or.inl h) (fun j h=>Or.inr ⟨j,h⟩) i hi
      · rintro (h|⟨i,h⟩)
        · exact ⟨0,h⟩
        · exact ⟨i.succ,h⟩
    rw [he,←ih z]
    cases a <;> simp [eq_comm]

omit [Fintype X] in
theorem injected_rank_tape_image (R : Finset X) (k : ℕ) (f : Fin k↪↥R) :
    drawnOrderFinset k (injectedRankTape R k f)=(univ : Finset (Fin k)).image (Subtype.val ∘ f) := by
  ext x
  simp only [drawn_order_finset_coordinate,injectedRankTape,Equiv.apply_symm_apply,
    Option.some.injEq,mem_image,mem_univ,true_and,Function.comp_apply]

theorem forest_injection_image_mean (R : Finset X) (k : ℕ) (hk : k≤R.card)
    [Fintype (Fin k↪↥R)] [Nonempty (Fin k↪↥R)] (f : Finset X→ℝ) :
    pathMean (uniformFinite (Fin k↪↥R))
      (fun w : Fin k↪↥R=>f ((univ : Finset (Fin k)).image (Subtype.val ∘ w)))=sliceMean R k f := by
  have h := true_uniform_ordered_draw_mean k R hk f
  rw [physical_ordered_row_is_uniform_injection R k hk,pathMean_mapLaw,pathMean_sliceLaw] at h
  have he : ((fun w=>f (drawnOrderFinset k w)) ∘ injectedRankTape R k)=
      (fun w : Fin k↪↥R=>f ((univ : Finset (Fin k)).image (Subtype.val ∘ w))) := by
    funext w
    exact congrArg f (injected_rank_tape_image R k w)
  rwa [he] at h

end
end JSP960.CriticalQuery.Predictable

