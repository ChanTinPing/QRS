module

public import SATEnergyActualKeptBranch
@[expose] public section

/-!
# Re-root an actual open child region with no incoming hard hit

Removing a leading physical address is an exact recoding, not a new
random draw. A child scene sees the same warning bits, named clauses,
hard states and clock labels when its old root supplied no hard hit.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

def shiftedHalfHistory (p : WholeHalf) (r : MarkedPath) (a : HalfAddress) : MarkedPath :=
  fun d => (wholeChild a p,subAddressCode a ((r (d+1)).2))

theorem shiftedHalf_warning (p : WholeHalf) (r : MarkedPath) (a : HalfAddress) (l : TapeAddress) :
    warningRead (shiftedHalfHistory p r a) l = warningRead r (a::l) := by
  unfold warningRead
  simp only [shiftedHalfHistory,List.length_cons,mem_subAddressCode]

def rerootChildWorld (w : RootClockWorld) (i : Fin 3) (a : HalfAddress) : RootClockWorld :=
  let p := tripleBareAt w.1.1 i
  let r := tripleMarkAt w.1.2 i
  let Z : HalfClockLabels := (fun l t => w.2.1 (i,a::l) t,fun l => w.2.2 (i,a::l))
  isolateClockHalf i (wholeChild a p,shiftedHalfHistory p r a,Z)

theorem rerootChild_bare (w : RootClockWorld) (i : Fin 3) (a : HalfAddress) :
    tripleBareAt (rerootChildWorld w i a).1.1 i = wholeChild a (tripleBareAt w.1.1 i) :=
  isolateClockHalf_bare i _

theorem rerootChild_marks (w : RootClockWorld) (i : Fin 3) (a : HalfAddress) :
    tripleMarkAt (rerootChildWorld w i a).1.2 i =
        shiftedHalfHistory (tripleBareAt w.1.1 i) (tripleMarkAt w.1.2 i) a := by
  unfold rerootChildWorld
  rw [isolateClockHalf_marked,ite_eq_left rfl]

theorem rerootChild_rootNoHit (w : RootClockWorld) (i : Fin 3) (a : HalfAddress) :
    ¬sceneIncoming (rerootChildWorld w i a).1 (i,[]) := by
  simpa [rerootChildWorld,sceneIncoming,receivedWarning] using
    isolateClockHalf_no_root_hit i
      (wholeChild a (tripleBareAt w.1.1 i),shiftedHalfHistory (tripleBareAt w.1.1 i)
      (tripleMarkAt w.1.2 i) a,(fun l t => w.2.1 (i,a::l) t),fun l => w.2.2 (i,a::l))

theorem rerootChild_localSafe (w : RootClockWorld) (i : Fin 3) (a : HalfAddress) (l : TapeAddress)
    (s : Bool) (hb : bareFromHistory (tripleMarkAt w.1.2 i) = tripleBareAt w.1.1 i) :
    completeLocalSafe (tripleMarkAt (rerootChildWorld w i a).1.2 i) l s =
      completeLocalSafe (tripleMarkAt w.1.2 i) (a::l) s := by
  rw [rerootChild_marks]
  unfold completeLocalSafe
  change (∀ j,j < (actualArm (walkHalves (wholeChild a (tripleBareAt w.1.1 i)) l) s).1 →
    _) = (∀ j,j < (actualArm (walkHalves (wholeChild a (bareFromHistory (tripleMarkAt w.1.2 i))) l) s).1 → _)
  rw [hb]
  simp only [shiftedHalf_warning,List.cons_append]

theorem rerootChild_incoming (w : RootClockWorld) (i : Fin 3) (a : HalfAddress) (l : TapeAddress)
    (hb : bareFromHistory (tripleMarkAt w.1.2 i) = tripleBareAt w.1.1 i)
    (hi : ¬sceneIncoming w.1 (i,[a])) :
    sceneIncoming (rerootChildWorld w i a).1 (i,l) = sceneIncoming w.1 (i,a::l) := by
  let z := rerootChildWorld w i a
  change sceneIncoming z.1 (i,l) = _
  induction l using List.reverseRecOn with
  | nil => exact propext ⟨fun h => (rerootChild_rootNoHit w i a h).elim,fun h => (hi h).elim⟩
  | append_singleton l c ih =>
    have he (u : RootClockWorld) (k : TapeAddress) :
        sceneIncoming u.1 (i,k++[c]) =
          childIncoming (tripleMarkAt u.1.2 i) k (sceneIncoming u.1 (i,k)) c := by
      unfold sceneIncoming
      exact receivedWarning_snoc _ _ _ _
    change sceneIncoming z.1 (i,l++[c]) = sceneIncoming w.1 (i,(a::l)++[c])
    rw [he z l,he w (a::l),ih]
    have hs (s : Bool) : completeLocalSafe (tripleMarkAt z.1.2 i) l s =
        completeLocalSafe (tripleMarkAt w.1.2 i) (a::l) s := rerootChild_localSafe w i a l s hb
    unfold childIncoming upwardHitFrom
    rw [hs true,hs false]
    simp only [show tripleMarkAt z.1.2 i =
      shiftedHalfHistory (tripleBareAt w.1.1 i) (tripleMarkAt w.1.2 i) a from rerootChild_marks w i a,
      shiftedHalf_warning,List.cons_append]

theorem rerootChild_hardMark (w : RootClockWorld) (i : Fin 3) (a : HalfAddress) (l : TapeAddress)
    (hb : bareFromHistory (tripleMarkAt w.1.2 i) = tripleBareAt w.1.1 i)
    (hi : ¬sceneIncoming w.1 (i,[a])) :
    sceneHardMark (rerootChildWorld w i a).1 (i,l) = sceneHardMark w.1 (i,a::l) := by
  unfold sceneHardMark
  rw [rerootChild_incoming w i a l hb hi]
  have hs := rerootChild_localSafe w i a l false hb
  unfold upwardHitFrom
  rw [hs,rerootChild_marks,shiftedHalf_warning]

theorem rerootChild_clauseExists (w : RootClockWorld) (i : Fin 3) (a : HalfAddress) (l : TapeAddress)
    (ha : a.2.1 < (actualArm (tripleBareAt w.1.1 i) a.1).1) (s : Bool) (j : ℕ) :
    rootClauseExists (rerootChildWorld w i a).1.1 (some ((i,l),s,j)) =
      rootClauseExists w.1.1 (some ((i,a::l),s,j)) := by
  unfold rootClauseExists rootVariableExists rootChildCount
  simp only [rerootChild_bare,List.length_cons,cons_mem_boundedAddresses,walkHalves,ha,true_and]

theorem rerootChild_rows (w : RootClockWorld) (i : Fin 3) (a : HalfAddress) (l : TapeAddress) :
    (rerootChildWorld w i a).2.1 (i,l) = w.2.1 (i,a::l) := by
  unfold rerootChildWorld isolateClockHalf
  simp only [ite_true]

theorem rerootChild_fallback (w : RootClockWorld) (i : Fin 3) (a : HalfAddress) (l : TapeAddress) :
    (rerootChildWorld w i a).2.2 (i,l) = w.2.2 (i,a::l) := by
  unfold rerootChildWorld isolateClockHalf
  simp only [ite_true]

section Rename
variable {X Y : Type} (U : X → Prop) (V : Y → Prop)
    (s : X → Prop) (t : Y → Prop) (f : X → X → Prop) (g : Y → Y → Prop) (R : X → Y)

theorem leastRound_on_scoped_rename
    (hU : ∀ x y,U y → f x y → U x)
    (hV : ∀ x y,V y → g x y → V x)
    (hmap : ∀ x,U x → V (R x))
    (hsurj : ∀ y,V y → ∃ x,U x ∧ R x=y)
    (hS : ∀ x,U x → (s x ↔ t (R x)))
    (hF : ∀ x y,U x → U y → (f x y ↔ g (R x) (R y)))
    (x : X) (hx : U x) :
    OrderHom.lfp (routeRound s f) x ↔ OrderHom.lfp (routeRound t g) (R x) := by
  rw [leastRound_has_path,leastRound_has_path]
  have he (d : ℕ) (x : X) (hx : U x) :
      pathSupports s f d x ↔ pathSupports t g d (R x) := by
    induction d generalizing x with
    | zero => rfl
    | succ d ih =>
      constructor
      · rintro (h|⟨y,hy,hf⟩)
        · exact Or.inl ((hS x hx).mp h)
        · have h1 := hU y x hx hf
          exact Or.inr ⟨R y,(ih y h1).mp hy,(hF y x h1 hx).mp hf⟩
      · rintro (h|⟨y,hy,hg⟩)
        · exact Or.inl ((hS x hx).mpr h)
        · obtain ⟨u,hu,rfl⟩ := hsurj y (hV y (R x) (hmap x hx) hg)
          exact Or.inr ⟨u,(ih u hu).mpr hy,(hF u x hu hx).mpr hg⟩
  exact exists_congr (fun d => he d x hx)

end Rename

#print axioms rerootChild_hardMark
#print axioms rerootChild_clauseExists
#print axioms leastRound_on_scoped_rename
end Response.SATModel.EnergyBridge
