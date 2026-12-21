module

public import CriticalQueryActualLateCalendarFromLayers
public import CriticalQueryActualLateCountWidthTail
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section

theorem frozen_take_tape_snoc_of_le {C : Type*} (n m : ℕ) (h : m≤n)
    (w : Path C n) (x : C) :
    takeTape (n+1) m (h.trans (Nat.le_succ _)) (snocMarkPath n w x)=takeTape n m h w := by
  induction n generalizing m with
  | zero =>
    have hm : m=0 := by omega
    subst m
    rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m =>
      change (w.1,takeTape (n+1) m _ (snocMarkPath n w.2 x))=(w.1,takeTape n m _ w.2)
      rw [ih]

theorem frozen_take_tape_refl {C : Type*} (n : ℕ) (w : Path C n) :
    takeTape n n le_rfl w=w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    change (w.1,takeTape n n le_rfl w.2)=w
    rw [ih]
    cases w
    rfl

theorem chronological_fixed_counts_take {C : Type*} (c : ℕ→C) (n m : ℕ) (hm : m≤n) :
    takeTape n m hm (chronologicalFixedCounts c n)=chronologicalFixedCounts c m := by
  induction n with
  | zero =>
    have he : m=0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases ht : m≤n
    · change takeTape (n+1) m _ (snocMarkPath n (chronologicalFixedCounts c n) (c n))=_
      rw [frozen_take_tape_snoc_of_le n m ht,ih ht]
    · have he : m=n+1 := by omega
      subst m
      exact frozen_take_tape_refl _ _

theorem take_frozen_calendar_older {C : Type*} (n m : ℕ) (a : Path C m) (b : Path C n) :
    takeTape (n+m) m (Nat.le_add_left _ _) (appendFrozenTape n m a b)=a := by
  induction m with
  | zero => cases a; rfl
  | succ m ih =>
    change (a.1,takeTape (n+m) m _ (appendFrozenTape n m a.2 b))=a
    rw [ih]
    cases a
    rfl

theorem physical_calendar_cut_older_is_prefix {C : Type*} {k : ℕ}
    (c : ℕ→C) (K : FrozenRawCalendarCut (chronologicalFixedCounts c k)) :
    K.older=chronologicalFixedCounts c K.early := by
  have renorm {i j : ℕ} (ht : i=j) (w : Path C i) (h : ht ▸ w=chronologicalFixedCounts c j) :
      w=chronologicalFixedCounts c i := by subst j; exact h
  have he := renorm K.covers _ K.agrees
  have hp := take_frozen_calendar_older K.recent K.early K.older K.window
  rw [he,chronological_fixed_counts_take] at hp
  exact hp.symm

theorem physical_calendar_cut_full_history {C : Type*} {k : ℕ} (p : Path C k)
    (K : FrozenRawCalendarCut p) :
    finalHistory K.recent (finalHistory K.early [] K.older) K.window=finalHistory k [] p := by
  rw [←frozen_history_append_split]
  have hg := frozen_history_under_cast K.covers (appendFrozenTape K.recent K.early K.older K.window)
  rw [K.agrees] at hg
  exact hg.symm

theorem chronological_count_prefix_positive {C : Type*} [Fintype C]
    (M : List C→FiniteLaw C) (c : ℕ→C) (T k : ℕ) (hk : k≤T)
    (hPos : 0<(pathLaw M [] T).mass (chronologicalFixedCounts c T)) :
    0<(pathLaw M [] k).mass (chronologicalFixedCounts c k) := by
  have h := actual_late_takeTape_positive M T k hk [] _ hPos
  rw [chronological_fixed_counts_take] at h
  exact h

#print axioms physical_calendar_cut_older_is_prefix
end
end JSP960.CriticalQuery.Predictable

