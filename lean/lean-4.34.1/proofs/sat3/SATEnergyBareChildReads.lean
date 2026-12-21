module

public import SATEnergyWholeStar
@[expose] public section

/-!
# Reading actual child halves out of a coherent Poisson window sequence

An address is (sign, clause position, child position within that clause).
Missing children go to a fixed compatible empty sequence, not a resample.
On the genuine generation map every valid child read recovers precisely
the original whole input from that same physical slot.
-/
noncomputable section
open MeasureTheory Filter Response.SATModel
namespace Response.SATModel.EnergyBridge

def phantomWindow : (d : ℕ) → FieldWindow d
  | 0 => windowField 1 (emptyWindow 1)
  | n+1 => emptyWindow (n+1)

theorem phantom_coarse (n : ℕ) : coarseWindow n (phantomWindow (n+1)) = phantomWindow n := by
  cases n with
  | zero => rfl
  | succ n =>
    have hz (f g : Fin 0 → FieldWindow n × FieldWindow n) :
        (⟨0,f⟩ : CountedReport (FieldWindow n × FieldWindow n)) = ⟨0,g⟩ :=
      congrArg (Sigma.mk 0) (funext (fun i => Fin.elim0 i))
    exact Prod.ext (hz _ _) (hz _ _)

abbrev HalfAddress := Bool × ℕ × Bool

section Select
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def pickCounted (fallback : X) (j : ℕ) (right : Bool) (p : CountedReport (X × X)) : X :=
  if h : j < p.1 then
    if right then (p.2 ⟨j,h⟩).2 else (p.2 ⟨j,h⟩).1
  else fallback

theorem pickCounted_measurable (fallback : X) (j : ℕ) (right : Bool) :
    Measurable (pickCounted fallback j right) := by
  apply measurable_of_sigma_components
  intro k
  by_cases h : j < k
  · cases right
    · have he : (fun p : Fin k → X × X => pickCounted fallback j false ⟨k,p⟩) =
          (fun p => (p ⟨j,h⟩).1) := funext (fun p => by simp [pickCounted,h])
      rw [he]
      exact measurable_fst.comp (measurable_pi_apply (⟨j,h⟩ : Fin k))
    · have he : (fun p : Fin k → X × X => pickCounted fallback j true ⟨k,p⟩) =
          (fun p => (p ⟨j,h⟩).2) := funext (fun p => by simp [pickCounted,h])
      rw [he]
      exact measurable_snd.comp (measurable_pi_apply (⟨j,h⟩ : Fin k))
  · have he : (fun p : Fin k → X × X => pickCounted fallback j right ⟨k,p⟩) =
        (fun _ => fallback) := funext (fun p => by simp [pickCounted,h])
    rw [he]
    exact measurable_const

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem pickCounted_map (g : X → Y) (fallback : X) (j : ℕ) (right : Bool)
    (p : CountedReport (X × X)) :
    pickCounted (g fallback) j right (rawRead (Prod.map g g) p) =
      g (pickCounted fallback j right p) := by
  rcases p with ⟨k,p⟩
  by_cases h : j < k <;> cases right <;> simp [pickCounted,rawRead,h]
end Select

def belowRoot (n : ℕ) (a : HalfAddress) (w : FieldWindow (n+1)) : FieldWindow n :=
  pickCounted (phantomWindow n) a.2.1 a.2.2 (if a.1 then w.1 else w.2)

theorem belowRoot_measurable (n : ℕ) (a : HalfAddress) : Measurable (belowRoot n a) := by
  cases h : a.1
  · have he : belowRoot n a = (fun w => pickCounted (phantomWindow n) a.2.1 a.2.2 w.2) :=
      funext (fun w => by simp [belowRoot,h])
    rw [he]
    exact (pickCounted_measurable (phantomWindow n) a.2.1 a.2.2).comp measurable_snd
  · have he : belowRoot n a = (fun w => pickCounted (phantomWindow n) a.2.1 a.2.2 w.1) :=
      funext (fun w => by simp [belowRoot,h])
    rw [he]
    exact (pickCounted_measurable (phantomWindow n) a.2.1 a.2.2).comp measurable_fst

theorem belowRoot_coarse (n : ℕ) (a : HalfAddress) (w : FieldWindow (n+2)) :
    belowRoot n a (coarseWindow (n+1) w) = coarseWindow n (belowRoot (n+1) a w) := by
  cases hs : a.1
  · simpa [belowRoot,coarseWindow,hs,phantom_coarse] using
      pickCounted_map (coarseWindow n) (phantomWindow (n+1)) a.2.1 a.2.2 w.2
  · simpa [belowRoot,coarseWindow,hs,phantom_coarse] using
      pickCounted_map (coarseWindow n) (phantomWindow (n+1)) a.2.1 a.2.2 w.1

def wholeChild (a : HalfAddress) (p : WholeHalf) : WholeHalf :=
  fun n => belowRoot n a (p (n+1))

theorem wholeChild_measurable (a : HalfAddress) : Measurable (wholeChild a) :=
  Measurable.of_eval (fun n => (belowRoot_measurable n a).comp (measurable_pi_apply (n+1)))

theorem wholeChild_coherent (a : HalfAddress) {p : WholeHalf} (hp : windowCoherent p) :
    windowCoherent (wholeChild a p) := by
  intro n
  unfold wholeChild
  rw [hp (n+1),belowRoot_coarse]

theorem wholeChild_recovers (p : WholeStar) (a : HalfAddress)
    (h : a.2.1 < (if a.1 then p.1 else p.2).1) :
    wholeChild a (gatherStar p) =
    let q := if a.1 then p.1 else p.2
    if a.2.2 then (q.2 ⟨a.2.1,h⟩).2 else (q.2 ⟨a.2.1,h⟩).1 := by
  funext n
  rcases a with ⟨sign,j,side⟩
  cases sign <;> cases side <;>
    simp [wholeChild,gatherStar,belowRoot,wholeReadLevel,pickCounted,rawRead] at h ⊢ <;> simp [h]

def walkHalves (p : WholeHalf) : List HalfAddress → WholeHalf
  | [] => p
  | a::l => walkHalves (wholeChild a p) l

theorem walkHalves_measurable (l : List HalfAddress) :
    Measurable (fun p => walkHalves p l) := by
  induction l with
  | nil => exact measurable_id
  | cons a l ih => exact ih.comp (wholeChild_measurable a)

theorem walkHalves_coherent {p : WholeHalf} (hp : windowCoherent p) (l : List HalfAddress) :
    windowCoherent (walkHalves p l) := by
  induction l generalizing p with
  | nil => exact hp
  | cons a l ih => exact ih (wholeChild_coherent a hp)

theorem walkHalves_actual_root_field {p : WholeHalf} (hp : windowCoherent p) (l : List HalfAddress) :
    (walkHalves p l) 0 = windowField 1 ((walkHalves p l) 1) :=
  (walkHalves_coherent hp l) 0

#print axioms belowRoot_coarse
#print axioms wholeChild_recovers
#print axioms walkHalves_measurable
#print axioms walkHalves_actual_root_field
end Response.SATModel.EnergyBridge