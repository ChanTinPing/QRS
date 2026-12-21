module

public import CriticalQueryActualLateFrozenCalendarSplit
public import CriticalQueryFrozenRawDelayedTV
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]

theorem fixed_count_raw_last_step_exact
    (M : List (C×X)→C→FiniteLaw X)
    (g : List (C×X)→C→X→Option A) (raw : List (C×X)→C→FiniteLaw (Option A))
    (h : List (C×(X×Option A))) (n : ℕ) (counts : Path C n) (c : C) :
    let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
    let P := fixedCountExplicitUpdates U n h counts
    let Q := fixedCountExplicitUpdates U (1+n) h (appendFrozenTape 1 n counts (c,PUnit.unit))
    let read := fun w : Path (X×Option A) (1+n) =>
      let z := splitFrozenTape 1 n w
      (mapPath Prod.snd n z.1,z.2.1.2)
    mapLaw Q read=
      mapLaw (join P (fun z=>raw (List.map eraseCountMark
        (finalHistory n h (zipCountLabels n counts z))) c)) (fun z=>(mapPath Prod.snd n z.1,z.2)) := by
  let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
  let P := fixedCountExplicitUpdates U n h counts
  let Q := fixedCountExplicitUpdates U (1+n) h (appendFrozenTape 1 n counts (c,PUnit.unit))
  let tail := fun z : Path (X×Option A) n=>finalHistory n h (zipCountLabels n counts z)
  let read := fun z : Path (X×Option A) n×Path (X×Option A) 1=>(mapPath Prod.snd n z.1,z.2.1.2)
  change mapLaw Q (read ∘ splitFrozenTape 1 n)=
    mapLaw (join P (fun z=>raw ((tail z).map eraseCountMark) c)) (fun z=>(mapPath Prod.snd n z.1,z.2))
  rw [←map_comp_law,fixed_count_split_frozen_law U n 1 h counts (c,PUnit.unit)]
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw,pathMean_mapLaw,pathMean_join_exact,pathMean_join_exact]
  apply sum_congr rfl
  intro z _
  congr 1
  have H : mapLaw (fixedCountExplicitUpdates U 1 (tail z) (c,PUnit.unit)) (fun a=>a.1.2)=
      raw ((tail z).map eraseCountMark) c := by
    let V := U (tail z) c
    let J := fun _ : X×Option A => (nilLaw : FiniteLaw (Path (X×Option A) 0))
    have HH : mapLaw (join V J) Prod.fst=V := by
      apply eqLaw_of_mass
      funext a
      rw [fst_map_mass]
      change (∑ x,V.mass a*(J a).mass x)=V.mass a
      rw [←mul_sum,(J a).total,mul_one]
    change mapLaw (join V J) (Prod.snd ∘ Prod.fst)=_
    rw [←map_comp_law,HH]
    exact fixed_count_step_raw_mark_marginal M g raw none _ c
  change pathMean (fixedCountExplicitUpdates U 1 (tail z) (c,PUnit.unit))
    (fun w=>f (mapPath Prod.snd n z,w.1.2))=
      pathMean (raw ((tail z).map eraseCountMark) c) (fun a=>f (mapPath Prod.snd n z,a))
  rw [←H,pathMean_mapLaw]
  rfl

#print axioms fixed_count_raw_last_step_exact
end
end JSP960.CriticalQuery.Predictable
