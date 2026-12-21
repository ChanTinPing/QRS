module

public import SATEnergyPortGroup
@[expose] public section

noncomputable section
open scoped Classical
open Finset MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.PortHead

variable {X A B J : Type} (t : X → PublicType) (w : ∀ x : X, Fin (t x).1 → A)
    (π : A → B) (code : J → B) (sig : B → Bool)
    (ht : ∀ x k, sig (π (w x k)) = (t x).2 k)

def seenCard (a : PublicType) (v : Fin a.1 → J) : ℕ :=
  Nat.card {x : X // (⟨(t x).1,fun k => π (w x k)⟩ : Σ n, Fin n → B) =
    ⟨a.1,fun k => code (v k)⟩}

include ht in
theorem seen_group (a : PublicType) (v : Fin a.1 → J)
    (hv : ∀ k, sig (code (v k)) = a.2 k)
    (x : X) (h : (⟨(t x).1,fun k => π (w x k)⟩ : Σ n, Fin n → B) =
      ⟨a.1,fun k => code (v k)⟩) : t x = a := by
  let f : (Σ n, Fin n → B) → PublicType := fun r => ⟨r.1,fun k => sig (r.2 k)⟩
  have hr := congrArg f h
  simpa only [f,ht,hv] using hr

include ht in
theorem seen_eq (a : PublicType) (v : Fin a.1 → J)
    (hv : ∀ k, sig (code (v k)) = a.2 k) :
    seenCard t w π code a v =
    Nat.card {y : Group t a // ∀ k, π (table t w a y k) = code (v k)} := by
  have hc (y : Group t a) :
      (⟨(t y.val).1,fun k => π (w y.val k)⟩ : Σ n, Fin n → B) =
        ⟨a.1,fun k => code (v k)⟩ ↔ ∀ k, π (table t w a y k) = code (v k) := by
    let f : (Σ n, Fin n → A) → (Σ n, Fin n → B) := fun r => ⟨r.1,fun k => π (r.2 k)⟩
    have he := congrArg f (table_eq t w a y)
    dsimp only [f] at he
    rw [he]
    simp only [Sigma.mk.injEq,heq_eq_eq,true_and,funext_iff]
  unfold seenCard
  refine Nat.card_congr ⟨fun x => ⟨⟨x.val,seen_group t w π code sig ht a v hv x.val x.property⟩,
    (hc _).mp x.property⟩,fun y => ⟨y.val.val,(hc y.val).mpr y.property⟩,
    fun x => rfl,fun y => rfl⟩

#print axioms seen_eq
end Response.SATModel.ReverseReport.PortHead
