module

public import Response.ER.Operator
@[expose] public section

/-! Transport a finite query ensemble from vertex colourings to the physical
socket assignments that are constant on vertex fibres. -/

open Response.ER Finset
noncomputable section
namespace Response.Regular.DotOuter

variable {V W Ω : Type} {k : ℕ}

def liftColour (p : W → V) (onto : Function.Surjective p) :
    (V → Fin k) ↪ (W → Fin k) :=
  ⟨fun f => f ∘ p, by
    intro f g eq
    funext v
    obtain ⟨w,rfl⟩ := onto v
    exact congrFun eq w⟩

def liftEnsemble (p : W → V) (onto : Function.Surjective p) (E : Ensemble V k) :
    Ensemble W k where
  run g := E.run (fun S => g (S.map (liftColour p onto)))
  rep := by
    obtain ⟨Γ,h,w,S,nn,total,he⟩ := E.rep
    exact ⟨Γ,h,w,fun i => (S i).map (liftColour p onto),nn,total,by
      funext g
      rw [he]
      rfl⟩

theorem restrict_lift [Fintype Ω] (p : W → V) (onto : Function.Surjective p)
    (T : Trial V k Ω) (U : Trial W k Ω) (g : ∀ o f, U.keep o (f ∘ p) ↔ T.keep o f)
    (S : Solutions V k) (o : Ω) :
    restrictBy U o (S.map (liftColour p onto)) =
      (restrictBy T o S).map (liftColour p onto) := by
  classical
  ext f
  simp only [restrictBy,mem_filter,mem_map]
  constructor
  · rintro ⟨⟨c,hc,rfl⟩,hm⟩
    exact ⟨c,⟨hc,(g o c).mp hm⟩,rfl⟩
  · rintro ⟨c,⟨hc,hm⟩,rfl⟩
    exact ⟨⟨c,hc,rfl⟩,(g o c).mpr hm⟩

theorem lift_advance [Fintype Ω] (p : W → V) (onto : Function.Surjective p)
    (T : Trial V k Ω) (U : Trial W k Ω) (w : ∀ o, U.mass o = T.mass o)
    (g : ∀ o f, U.keep o (f ∘ p) ↔ T.keep o f) (E : Ensemble V k) :
    advance U (liftEnsemble p onto E) = liftEnsemble p onto (advance T E) := by
  apply Ensemble.ext
  funext f
  simp only [advance,liftEnsemble]
  congr 1
  funext S
  exact sum_congr rfl fun o _ => by rw [w,restrict_lift p onto T U g]

theorem lift_advance_edge (p : W → V) (onto : Function.Surjective p)
    (i j : W) (E : Ensemble V k) :
    advance (edgeTrial k i j) (liftEnsemble p onto E) =
      liftEnsemble p onto (advance (edgeTrial k (p i) (p j)) E) :=
  lift_advance p onto _ _ (fun _ => rfl) (fun _ _ => Iff.rfl) E

theorem lift_advance_unary (p : W → V) (onto : Function.Surjective p) (hk : 2 ≤ k)
    (i : W) (a : UnitInterval) (E : Ensemble V k) :
    advance (unary hk i a) (liftEnsemble p onto E) =
      liftEnsemble p onto (advance (unary hk (p i) a) E) :=
  lift_advance p onto _ _ (fun _ => rfl) (fun _ _ => Iff.rfl) E

theorem lift_preserves_survival (p : W → V) (onto : Function.Surjective p)
    (E : Ensemble V k) (m : ℕ) :
    survival m (liftEnsemble p onto E) = survival m E := by
  have h (S : Solutions V k) : survives (S.map (liftColour p onto)) = survives S := by
    simp only [survives, map_nonempty]
  unfold survival
  simp only [liftEnsemble,h]

#print axioms lift_advance
#print axioms lift_preserves_survival
end Response.Regular.DotOuter
