module

public import Response.ERLower.BlankSew
@[expose] public section

/-! Ordered old requests followed by ordered repair requests are exactly
one list with its suffix retained. This uses neither a bipartition nor
the absence of fixed points in the reversal. -/
open Fintype Finset Equiv Response.ER.Probe
open scoped Classical
noncomputable section
namespace Response.ERLower
open Response.SATGraph Pairing
variable {A S I J : Type} [Fintype A] [Fintype S] [Fintype I] [Fintype J]
variable {rev : A → A} {w : S → A} (hr : Function.Involutive rev) (a : I → A) (b : J → A)

def suffixTrace (d : BlankOrder rev w (Sum.elim a b)) (j : J) : S × S :=
  (d.old (Sum.inr j,false),d.old (Sum.inr j,true))

omit [Fintype A] [Fintype S] [Fintype I] [Fintype J] in
theorem blank_full_available [Nonempty (BlankOrder rev w a)]
    [∀ d : BlankOrder rev w a,Nonempty ((sewBlank hr d).Order b)] :
    Nonempty (BlankOrder rev w (Sum.elim a b)) := by
  let old : BlankOrder rev w a := Classical.choice inferInstance
  let repair : (sewBlank hr old).Order b := Classical.choice inferInstance
  exact ⟨(Pairing.blank rev w).combine old hr repair⟩

theorem repair_is_suffix [Nonempty (BlankOrder rev w a)]
    [∀ d : BlankOrder rev w a,Nonempty ((sewBlank hr d).Order b)]
    (f : Pairing rev w → (J → S × S) → ℝ) :
    letI := blank_full_available (w:=w) hr a b
    avg (uniform (BlankOrder rev w (Sum.elim a b))) (fun d =>
        f (sewBlank hr d) (suffixTrace a b d)) =
      avg (uniform (BlankOrder rev w a)) (fun old =>
        avg (uniform ((sewBlank hr old).Order b)) (fun repair =>
          f ((sewBlank hr old).sew repair hr) (fun j => (repair.old (j,false),repair.old (j,true))))) := by
  let _ : ∀ d : (Pairing.blank rev w).Order a,Nonempty (((Pairing.blank rev w).sew d hr).Order b) :=
    fun d => by change Nonempty ((sewBlank hr d).Order b); infer_instance
  let _ : Nonempty ((Pairing.blank rev w).Order (Sum.elim a b)) := blank_full_available (w:=w) hr a b
  rw [Pairing.uniform_batches (Pairing.blank rev w) hr a b]
  apply congrArg (avg _)
  funext old
  apply congrArg (avg _)
  funext repair
  rw [show sewBlank hr ((Pairing.blank rev w).combine old hr repair)=
        (sewBlank hr old).sew repair hr from
      (Pairing.blank rev w).sew_combine old hr repair]
  rfl

end Response.ERLower

#print axioms Response.ERLower.repair_is_suffix
