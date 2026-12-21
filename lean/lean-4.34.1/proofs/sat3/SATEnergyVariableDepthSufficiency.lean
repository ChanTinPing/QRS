module

public import SATEnergyActualVariableWordLaw
@[expose] public section

/-! The next depth-d variable word requires only the depth-d child bare
shapes and the single incoming hit per clause. In particular a reverse
pair's unseen warnings are not used separately, and increasing/replacing
its hidden deeper tapes cannot alter this word. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
namespace Response.SATModel.EnergyBridge

def bareChildShape (k : ℕ) (p : WholeClauseHalf) : BareShape k×BareShape k :=
  (readBareShape k (p.1 k),readBareShape k (p.2 k))

theorem gather_bareShape_succ (k : ℕ) (p : WholeStar) :
    readBareShape (k+1) (gatherStar p (k+1)) =
      (rawRead (bareChildShape k) p.1,rawRead (bareChildShape k) p.2) := rfl

def eraseCountedPort {X : Type} (j : ℕ) : CountedReport X→CountedReport X
  | ⟨0,a⟩=>⟨0,a⟩
  | ⟨n+1,a⟩=>if h:j<n+1 then ⟨n,Fin.removeNth ⟨j,h⟩ a⟩ else ⟨n+1,a⟩

theorem rawRead_erasePort {X Y : Type} (f : X→Y) (j : ℕ) (w : CountedReport X) :
    rawRead f (eraseCountedPort j w)=eraseCountedPort j (rawRead f w) := by
  rcases w with ⟨_ | n,a⟩
  · rfl
  · rw [eraseCountedPort]
    by_cases h : j<n+1
    · rw [dite_eq_left h]
      simp only [rawRead,eraseCountedPort,dite_eq_left h]
      rfl
    · rw [dite_eq_right h]
      simp only [rawRead,eraseCountedPort,dite_eq_right h]

theorem rawRead_removeClausePort {Y : Type} (f : WholeClauseHalf→Y) (j : ℕ) (w : CountedReport WholeClauseHalf) :
    rawRead f (removeClausePort j w)=eraseCountedPort j (rawRead f w) := by
  have he : removeClausePort j w=eraseCountedPort j w := by
    rcases w with ⟨_ | n,a⟩ <;> rfl
  rw [he,rawRead_erasePort]

def armBareAgree (d : ℕ) (p q : WholeStar) : Prop :=
  ∀ k≤d,∀ s,rawRead (bareChildShape k) (originalSignArm p s) =
    rawRead (bareChildShape k) (originalSignArm q s)

def rootHitsAgree (w v : RootVariableWorld) : Prop :=
  ∀ s j,j<(originalSignArm w.1 s).1→namedRootClauseHit s j w.2=namedRootClauseHit s j v.2

theorem armBareAgree_length {d : ℕ} {p q : WholeStar} (h : armBareAgree d p q) (s : Bool) :
    (originalSignArm p s).1=(originalSignArm q s).1 :=
  congrArg (fun w : CountedReport (BareShape 0×BareShape 0)=>w.1) (h 0 (Nat.zero_le _) s)

theorem previousArmSafe_agree {d : ℕ} {w v : RootVariableWorld}
    (h : armBareAgree d w.1 v.1) (hHit : rootHitsAgree w v) (s : Bool) (skip : Option ℕ) :
    previousArmSafe s skip w↔previousArmSafe s skip v := by
  have hL := armBareAgree_length h s
  unfold previousArmSafe
  constructor
  · intro H j hj hJ
    have h' : j<(originalSignArm w.1 s).1 := hL.symm ▸ hj
    exact (hHit s j h').symm.trans (H j h' hJ)
  · intro H j hj hJ
    exact (hHit s j hj).trans (H j (hL ▸ hj) hJ)

theorem variablePortBits_agree {d : ℕ} {w v : RootVariableWorld} (h : armBareAgree d w.1 v.1)
    (hHit : rootHitsAgree w v) (s : Bool) (j : ℕ) (hj : j<(originalSignArm w.1 s).1) :
    variablePortBits s j w=variablePortBits s j v := by
  apply Prod.ext
  · change decide (¬previousArmSafe (!s) none w ∧ previousArmSafe s (some j) w) =
      decide (¬previousArmSafe (!s) none v ∧ previousArmSafe s (some j) v)
    rw [previousArmSafe_agree h hHit,previousArmSafe_agree h hHit]
  · exact hHit s j hj

theorem rawClauseAt_shape_of_read_eq (k j : ℕ) {p q : CountedReport WholeClauseHalf}
    (h : rawRead (bareChildShape k) p=rawRead (bareChildShape k) q) (hj : j<p.1) :
    bareChildShape k (rawClauseAt j p)=bareChildShape k (rawClauseAt j q) := by
  let H := fun w : CountedReport (BareShape k×BareShape k) =>
    if hh : j<w.1 then w.2 ⟨j,hh⟩ else bareChildShape k (phantomWindow,phantomWindow)
  have he := congrArg H h
  have hL : p.1=q.1 := congrArg (fun w : CountedReport (BareShape k×BareShape k)=>w.1) h
  have hk : j<q.1 := hL ▸ hj
  change (if hh : j<p.1 then bareChildShape k (p.2 ⟨j,hh⟩) else _) =
    (if hh : j<q.1 then bareChildShape k (q.2 ⟨j,hh⟩) else _) at he
  rw [dite_eq_left hj,dite_eq_left hk] at he
  simpa only [rawClauseAt,pickCounted,dite_eq_left hj,dite_eq_left hk,Bool.false_eq_true,ite_false,ite_true] using he

theorem variablePortBare_prefix_agree {d : ℕ} {p q : WholeStar} (h : armBareAgree d p q)
    (s : Bool) (j : ℕ) (k : ℕ) (hk : k≤d) (hj : j<(originalSignArm p s).1) :
    (readBareShape k ((variablePortBare s j p).1 k),bareChildShape k (variablePortBare s j p).2) =
      (readBareShape k ((variablePortBare s j q).1 k),bareChildShape k (variablePortBare s j q).2) := by
  apply Prod.ext
  · cases k with
    | zero => rfl
    | succ k =>
      unfold variablePortBare
      rw [gather_bareShape_succ,gather_bareShape_succ,rawRead_removeClausePort,rawRead_removeClausePort,
        h k (Nat.le_of_succ_le hk) (!s),h k (Nat.le_of_succ_le hk) s]
  · exact rawClauseAt_shape_of_read_eq k j (h k hk s) hj

theorem variablePortSymbol_visible_agree {d : ℕ} {w v : RootVariableWorld}
    (h : armBareAgree d w.1 v.1) (hHit : rootHitsAgree w v)
    (s : Bool) (j : ℕ) (hj : j<(originalSignArm w.1 s).1) :
    variablePortSymbol d s j w=variablePortSymbol d s j v := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext k
      exact variablePortBare_prefix_agree h s j k.val (Nat.le_of_lt_succ k.isLt) hj
    · exact variablePortBits_agree h hHit s j hj

#print axioms variablePortSymbol_visible_agree
end Response.SATModel.EnergyBridge
