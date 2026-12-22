module

public import CriticalQueryActualLateOrdinalRawPath
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]

def chronologicalFixedCounts (c : ℕ→C) : (n : ℕ)→Path C n
  | 0=>PUnit.unit
  | n+1=>snocMarkPath n (chronologicalFixedCounts c n) (c n)

structure FrozenRawCalendarCut {n : ℕ} (p : Path C n) where
  early : ℕ
  recent : ℕ
  older : Path C early
  window : Path C recent
  covers : recent+early=n
  agrees : covers ▸ appendFrozenTape recent early older window=p

def frozenCausalRawLaw (M : List (C×X)→C→FiniteLaw X)
    (g : List (C×X)→C→X→Option A) (raw : List (C×X)→C→FiniteLaw (Option A))
    (h : List (C×(X×Option A))) (c : ℕ→C) (n : ℕ) :=
  let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
  mapLaw (fixedCountExplicitUpdates U n h (chronologicalFixedCounts c n)) (mapPath Prod.snd n)

theorem full_frozen_raw_marks_tv_from_calendar_cuts
    (M : List (C×X)→C→FiniteLaw X)
    (g : List (C×X)→C→X→Option A) (raw : List (C×X)→C→FiniteLaw (Option A))
    (h : List (C×(X×Option A))) (c : ℕ→C) (T : ℕ)
    (K : ∀ k,FrozenRawCalendarCut (chronologicalFixedCounts c k))
    (x0 : ∀ k,Path X (K k).recent)
    (β : ℝ) (η : ℕ→ℝ) (target : ℕ→A→ℝ)
    (hβ : 0≤β) (hβ1 : β≤1)
    (hRaw : ∀ H a,probability (raw H a) (fun x=>x≠none)≤β)
    (ht : ∀ k i,0≤target k i) (htsum : ∀ k,(∑ i,target k i)≤1)
    (hBias :
      let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
      ∀ k<T,∀ z : Path (X×Option A) (K k).early,
        0<(fixedCountExplicitUpdates U (K k).early h (K k).older).mass z→
        let s := (finalHistory (K k).early h (zipCountLabels (K k).early (K k).older z)).map eraseCountMark
        hazardL1 (hazardMean (fixedCountExplicitUpdates M (K k).recent s (K k).window)
          (rawCurrentRates raw (K k).recent s (K k).window (c k))) (target k)≤η k) :
    halfMassL1 (frozenCausalRawLaw M g raw h c T)
      (fixedIndependentMarkProduct (fun k=>categoricalHazard (target k) (ht k) (htsum k)) T)≤
      ∑ k∈range T, (η k+4*((K k).recent:ℝ)*β^2) := by
  let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
  let R := frozenCausalRawLaw M g raw h c
  let Q := fun k=>categoricalHazard (target k) (ht k) (htsum k)
  have h0 : R 0=nilLaw := by
    apply finite_law_eq_of_path_means
    intro f
    change pathMean (mapLaw (nilLaw : FiniteLaw (Path (X×Option A) 0)) (mapPath Prod.snd 0)) f=_
    erw [pathMean_mapLaw]
    rfl
  apply late_full_mark_tv_of_local_prefix_budgets R Q _ h0 T
  intro k hk
  let D := K k
  let m := D.early
  let n := D.recent
  have hm : n+m=k := D.covers
  have hBias' : ∀ z : Path (X×Option A) m,0<(fixedCountExplicitUpdates U m h D.older).mass z→
        let s := (finalHistory m h (zipCountLabels m D.older z)).map eraseCountMark
        hazardL1 (hazardMean (fixedCountExplicitUpdates M n s D.window)
          (rawCurrentRates raw n s D.window (c k))) (target k)≤η k :=
    hBias k hk
  have hh := fixed_count_two_cut_delayed_tv M g raw h m n D.older D.window (c k) (x0 k)
    (target k) β (η k) hβ hβ1 hRaw (ht k) (htsum k) hBias'
  let s := fun w : Path (Option A) (n+m)×Option A=>snocMarkPath (n+m) w.1 w.2
  have hf := (halfMassL1_mapLaw_contraction _ _ s).trans hh
  dsimp only at hf
  rw [map_comp_law] at hf
  have hre : s ∘ frozenRawTwoCutView (X:=X) m n=
      mapPath Prod.snd (n+m+1) ∘ frozenSnocReassociate n m := by
    funext z
    exact frozen_readout_snoc_from_two_cut m n z
  rw [hre,←map_comp_law,fixed_count_snoc_reassociated_law] at hf
  have hAgree : hm ▸ appendFrozenTape n m D.older D.window=chronologicalFixedCounts c k := D.agrees
  have align {j k : ℕ} (he : j=k) (w : Path C j)
      (hw : he ▸ w=chronologicalFixedCounts c k) : w=chronologicalFixedCounts c j := by
    subst k
    exact hw
  have hEqual := align hm _ hAgree
  rw [hEqual] at hf
  have hck : c k=c (n+m) := congrArg c hm.symm
  have htk : Q k=Q (n+m) := congrArg Q hm.symm
  change halfMassL1
    (mapLaw (fixedCountExplicitUpdates U (n+m+1) h
      (snocMarkPath (n+m) (chronologicalFixedCounts c (n+m)) (c k))) (mapPath Prod.snd (n+m+1)))
    (mapLaw (join (R (n+m)) (fun _=>Q k)) s)≤_ at hf
  rw [hck,htk] at hf
  let hLocal (j : ℕ) : Prop :=
    (show Prop from halfMassL1 (R (j+1))
      (mapLaw (join (R j) (fun _=>Q j)) (fun wa=>snocMarkPath j wa.1 wa.2))≤η k+4*(n:ℝ)*β^2)
  have hM : hLocal (n+m) := hf
  exact Eq.mp (congrArg hLocal hm) hM

#print axioms full_frozen_raw_marks_tv_from_calendar_cuts
end
end JSP960.CriticalQuery.Predictable

