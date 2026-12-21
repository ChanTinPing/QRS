module

public import SATEnergyActualClockHalfLocality
public import SATEnergyActualClockRepair
@[expose] public section

/-!
# The tested clause's soft cavity read is a function of just one half

Isolate its actual bare half, complete BP history and local label
array, replacing all other halves by dummy empty records. When its
incoming hard bit is zero, the closed upward computation and every
one of its cavity rounds are unchanged. In particular any real soft
endpoint of the test clause satisfies this condition.
-/
noncomputable section
open scoped Classical
open MeasureTheory
namespace Response.SATModel.EnergyBridge

abbrev HalfClockLabels := (TapeAddress → ℕ → Option Bool × Bool) × (TapeAddress → Bool)
abbrev HalfClockWorld := WholeHalf × MarkedPath × HalfClockLabels

def halfClockRestriction (w : RootClockWorld) (i : Fin 3) : HalfClockWorld :=
  (tripleBareAt w.1.1 i,tripleMarkAt w.1.2 i,
    (fun a t => w.2.1 (i,a) t),fun a => w.2.2 (i,a))

def dummyMarkedHalf : MarkedPath := fun _ => (phantomWindow,∅)

def isolateClockHalf (i : Fin 3) (x : HalfClockWorld) : RootClockWorld :=
  let bare := fun j : Fin 3 => if j=i then x.1 else phantomWindow
  let marked := fun j : Fin 3 => if j=i then x.2.1 else dummyMarkedHalf
  (((bare 0,bare 1,bare 2),(marked 0,marked 1,marked 2)),
    (fun v r => if v.1=i then x.2.2.1 v.2 r else (none,false)),
    fun v => if v.1=i then x.2.2.2 v.2 else false)

theorem isolateClockHalf_bare (i : Fin 3) (x : HalfClockWorld) :
    tripleBareAt (isolateClockHalf i x).1.1 i = x.1 := by
  fin_cases i <;> simp [isolateClockHalf,tripleBareAt]

theorem isolateClockHalf_marked (i j : Fin 3) (x : HalfClockWorld) :
    tripleMarkAt (isolateClockHalf i x).1.2 j = if j=i then x.2.1 else dummyMarkedHalf := by
  fin_cases j <;> simp [isolateClockHalf,tripleMarkAt]

theorem isolateClockHalf_no_root_hit (i : Fin 3) (x : HalfClockWorld) :
    ¬rootReceives (isolateClockHalf i x).1.2 i := by
  intro h
  have hzero : ∀ j : Fin 3,j≠i → warningRead (tripleMarkAt (isolateClockHalf i x).1.2 j) [] = false := by
    intro j hji
    rw [isolateClockHalf_marked,ite_eq_right hji]
    simp [warningRead,dummyMarkedHalf]
  have hne : ∃ j : Fin 3,j≠i := by
    by_cases hi : i=0
    · exact ⟨1,by simp [hi]⟩
    · exact ⟨0,Ne.symm hi⟩
  obtain ⟨j,hj⟩ := hne
  have ht := h j hj
  rw [hzero j hj] at ht
  contradiction

theorem softRoot_no_receivedWarning (w : RootClockWorld) (i : Fin 3) (hs : trueSoft w none i) :
    ¬rootReceives w.1.2 i := by
  intro h
  have hr : sceneIncoming w.1 (i,[]) := by simpa [sceneIncoming,receivedWarning] using h
  change sceneHardMark w.1 (i,[]) = none at hs
  by_cases hw : warningRead (tripleMarkAt w.1.2 i) [] = true <;> simp [sceneHardMark,hr,hw] at hs

theorem isolatedCavity_eq_actual (w : RootClockWorld) (i : Fin 3) (L : ℕ)
    (h : ¬rootReceives w.1.2 i) :
    trueCavityReq w (actualClockHistory w L) none i =
      trueCavityReq (isolateClockHalf i (halfClockRestriction w i))
        (actualClockHistory (isolateClockHalf i (halfClockRestriction w i)) L) none i := by
  let z := isolateClockHalf i (halfClockRestriction w i)
  have hm : tripleMarkAt w.1.2 i = tripleMarkAt z.1.2 i := by
    unfold z
    rw [isolateClockHalf_marked,ite_eq_left rfl]
    rfl
  have hb : tripleBareAt w.1.1 i = tripleBareAt z.1.1 i := (isolateClockHalf_bare i (halfClockRestriction w i)).symm
  have hroot : rootReceives w.1.2 i = rootReceives z.1.2 i :=
    propext ⟨fun h' => (h h').elim,fun hz => (isolateClockHalf_no_root_hit i (halfClockRestriction w i) hz).elim⟩
  refine actualRootCavity_on_half (ClockHalfAgrees_of_own_data hb hm hroot ?_ ?_) L
  · intro v hv
    funext t
    unfold z isolateClockHalf halfClockRestriction
    simp only [hv,ite_true]
    rw [← show v = (i,v.2) from Prod.ext hv rfl]
  · intro v hv
    unfold z isolateClockHalf halfClockRestriction
    simp only [hv,ite_true]
    rw [← show v = (i,v.2) from Prod.ext hv rfl]

def isolatedClock (i : Fin 3) (L : ℕ) (x : HalfClockWorld) : ℕ :=
  let z := isolateClockHalf i x
  firstClock L (trueCavityReq z (actualClockHistory z L) none i)

theorem actualSoftRoot_clock_read (w : RootClockWorld) (i : Fin 3) (L : ℕ)
    (hs : trueSoft w none i) :
    firstClock L (trueCavityReq w (actualClockHistory w L) none i) =
      isolatedClock i L (halfClockRestriction w i) := by
  rw [isolatedClock,isolatedCavity_eq_actual w i L (softRoot_no_receivedWarning w i hs)]

#print axioms isolatedCavity_eq_actual
#print axioms actualSoftRoot_clock_read
end Response.SATModel.EnergyBridge