module

public import Response.Regular.DotOutsideEnsemble
public import Response.Regular.DotOutsideRotation
@[expose] public section

/-! Finite killed regular query schedules on an explicit physical socket
permutation. All graph-model limits are downstream. -/

open Response.ER
noncomputable section
namespace Response.Regular.DotOuter

variable {N k : ℕ}

abbrev SocketPerm (N : ℕ) := Equiv.Perm (Fin N)

def edgeAt (σ : SocketPerm N) (i : ℕ) (E : Ensemble (Fin N) k) :
    Ensemble (Fin N) k :=
  if h : 2*i+1 < N then
    advance (edgeTrial k (σ ⟨2*i,by omega⟩) (σ ⟨2*i+1,h⟩)) E
  else E

def unaryAt (σ : SocketPerm N) (i : ℕ) (hk : 2 ≤ k) (a : UnitInterval)
    (E : Ensemble (Fin N) k) : Ensemble (Fin N) k :=
  if h : i < N then advance (unary hk (σ ⟨i,h⟩) a) E else E

def edgePrefix (σ : SocketPerm N) (E : Ensemble (Fin N) k) :
    ℕ → Ensemble (Fin N) k
  | 0 => E
  | t+1 => edgeAt σ t (edgePrefix σ E t)

def unaryPrefix (σ : SocketPerm N) (base : ℕ) (hk : 2 ≤ k) (a : UnitInterval)
    (E : Ensemble (Fin N) k) : ℕ → Ensemble (Fin N) k
  | 0 => E
  | t+1 => unaryAt σ (base+t) hk a (unaryPrefix σ base hk a E t)

def stateOf (σ : SocketPerm N) (hk : 2 ≤ k) (a : UnitInterval)
    (E : Ensemble (Fin N) k) (e h : ℕ) : Ensemble (Fin N) k :=
  unaryPrefix σ (2*e) hk a (edgePrefix σ E e) h

def killedPayoff (σ : SocketPerm N) (hk : 2 ≤ k) (a : UnitInterval)
    (m : ℕ) (E : Ensemble (Fin N) k) (e h : ℕ) : ℝ :=
  if 2*e+h ≤ N then survival m (stateOf σ hk a E e h) else 0

theorem edgePrefix_congr (σ τ : SocketPerm N) (E : Ensemble (Fin N) k)
    (e : ℕ) (agree : ∀ i : Fin N, (i:ℕ)<2*e → σ i = τ i) :
    edgePrefix σ E e = edgePrefix τ E e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [edgePrefix]
    rw [ih (fun i hi => agree i (by omega))]
    unfold edgeAt
    split
    · rename_i fit
      rw [agree (⟨2*e,by omega⟩ : Fin N) (by change 2*e < 2*(e+1); omega),
        agree (⟨2*e+1,fit⟩ : Fin N) (by change 2*e+1 < 2*(e+1); omega)]
    · rfl

theorem unaryPrefix_congr (σ τ : SocketPerm N) (base : ℕ) (hk : 2 ≤ k)
    (a : UnitInterval) (E : Ensemble (Fin N) k) (h : ℕ)
    (agree : ∀ i : Fin N, base ≤ (i:ℕ) → (i:ℕ)<base+h → σ i = τ i) :
    unaryPrefix σ base hk a E h = unaryPrefix τ base hk a E h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [unaryPrefix]
    rw [ih (fun i lo hi => agree i lo (by omega))]
    unfold unaryAt
    split
    · rename_i pool
      rw [agree (⟨base+h,pool⟩ : Fin N) (by change base ≤ base+h; omega)
        (by change base+h < base+(h+1); omega)]
    · rfl

theorem state_congr (σ τ : SocketPerm N) (hk : 2 ≤ k) (a : UnitInterval)
    (E : Ensemble (Fin N) k) (e h : ℕ)
    (agree : ∀ i : Fin N, (i:ℕ)<2*e+h → σ i = τ i) :
    stateOf σ hk a E e h = stateOf τ hk a E e h := by
  unfold stateOf
  rw [edgePrefix_congr σ τ E e (fun i hi => agree i (by omega))]
  exact unaryPrefix_congr σ τ (2*e) hk a _ h (fun i _ hi => agree i hi)

theorem state_append_unary (σ : SocketPerm N) (hk : 2 ≤ k) (a : UnitInterval)
    (E : Ensemble (Fin N) k) {e h : ℕ} (fit : 2*e+h < N) :
    stateOf σ hk a E e (h+1) =
      advance (unary hk (σ ⟨2*e+h,fit⟩) a) (stateOf σ hk a E e h) := by
  simp only [stateOf,unaryPrefix,unaryAt,dite_eq_left fit]

theorem unaryPrefix_comm (σ : SocketPerm N) (b : ℕ) (hk : 2 ≤ k)
    (a : UnitInterval) (E : Ensemble (Fin N) k) {Ω : Type} [Fintype Ω]
    (T : Trial (Fin N) k Ω) (h : ℕ) :
    unaryPrefix σ b hk a (advance T E) h = advance T (unaryPrefix σ b hk a E h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [unaryPrefix,ih,unaryAt]
    split
    · exact advance_comm _ _ _
    · rfl


/-- Exchanging the new real pair with the already drawn unary block is an
exact reindexing, not a change of the uniform pairing law. -/
theorem state_append_pair (σ : SocketPerm N) (hk : 2 ≤ k) (a : UnitInterval)
    (E : Ensemble (Fin N) k) {e h : ℕ} (fit : 2*e+h+2 ≤ N) :
    stateOf ((insertPair (2*e) h fit).trans σ) hk a E (e+1) h =
      advance (edgeTrial k (σ ⟨2*e+h,by omega⟩) (σ ⟨2*e+h+1,by omega⟩))
        (stateOf σ hk a E e h) := by
  let π := insertPair (2*e) h fit
  let τ : SocketPerm N := π.trans σ
  have early : edgePrefix τ E e = edgePrefix σ E e := by
    apply edgePrefix_congr
    intro i hi
    change σ (π i) = σ i
    rw [pairRotation_fixed fit hi]
  have fits : 2*e+1 < N := by omega
  have left : τ ⟨2*e,by omega⟩ = σ ⟨2*e+h,by omega⟩ := by
    change σ (π ⟨2*e,by omega⟩) = _
    apply congrArg σ
    apply Fin.ext
    exact pairRotation_new fit (i:=⟨2*e,by omega⟩) (by simp) (by simp)
  have right : τ ⟨2*e+1,fits⟩ = σ ⟨2*e+h+1,by omega⟩ := by
    change σ (π ⟨2*e+1,fits⟩) = _
    apply congrArg σ
    apply Fin.ext
    have own := pairRotation_new fit (i:=⟨2*e+1,fits⟩) (by change 2*e ≤ 2*e+1; omega)
      (by change 2*e+1 < 2*e+2; omega)
    simpa [Nat.add_right_comm] using own
  have shifted (P : Ensemble (Fin N) k) : ∀ t ≤ h,
      unaryPrefix τ (2*(e+1)) hk a P t = unaryPrefix σ (2*e) hk a P t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [unaryPrefix,ih (by omega),unaryAt]
      have h1 : 2*(e+1)+t<N := by omega
      have h2 : 2*e+t<N := by omega
      rw [dite_eq_left h1,dite_eq_left h2]
      have pt : τ ⟨2*(e+1)+t,h1⟩ = σ ⟨2*e+t,h2⟩ := by
        change σ (π ⟨2*(e+1)+t,h1⟩) = _
        apply congrArg σ
        apply Fin.ext
        have ow := pairRotation_single fit (i:=⟨2*(e+1)+t,h1⟩)
          (by change 2*e+2 ≤ 2*(e+1)+t; omega)
          (by change 2*(e+1)+t < 2*e+h+2; omega)
        exact ow.trans (by change (2*(e+1)+t)-2 = 2*e+t; omega)
      rw [pt]
  change stateOf τ hk a E (e+1) h = _
  unfold stateOf
  rw [shifted _ h le_rfl,edgePrefix,edgeAt,dite_eq_left fits,early,left,right,unaryPrefix_comm]

theorem full_pair_average (hk : 2 ≤ k) (a : UnitInterval) (m : ℕ)
    (E : Ensemble (Fin N) k) {e h : ℕ} (fit : 2*e+h+2 ≤ N) :
    (∑ σ : SocketPerm N, killedPayoff σ hk a m E (e+1) h) =
      ∑ σ : SocketPerm N, survival m (advance (edgeTrial k
        (σ ⟨2*e+h,by omega⟩) (σ ⟨2*e+h+1,by omega⟩)) (stateOf σ hk a E e h)) := by
  let π := insertPair (2*e) h fit
  have hEq := perm_sum_comp π (fun σ => killedPayoff σ hk a m E (e+1) h)
  rw [← hEq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold killedPayoff
  rw [ite_eq_left (by omega),state_append_pair σ hk a E fit]

#print axioms state_append_pair
#print axioms full_pair_average

#print axioms state_congr
#print axioms state_append_unary
end Response.Regular.DotOuter
