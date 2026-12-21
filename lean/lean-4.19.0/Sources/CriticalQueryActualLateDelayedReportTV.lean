module

public import CriticalQueryActualLateFrozenLastRaw
@[expose] public section

/-! A delayed window keeps the literal recent mark tape. The current
row genuinely uses its conditional raw law, and the replacement sees
only averaged rates under the untouched label process. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X A H Y : Type*} [Fintype X] [Fintype A] [Fintype H] [Fintype Y]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y]

omit [Fintype X] [Fintype A] [Fintype H] [Fintype Y] [DecidableEq X] [DecidableEq A] [DecidableEq Y] in
theorem erase_final_frozen_marks (n : ℕ) (h : List (C×(X×Option A)))
    (c : Path C n) (w : Path (X×Option A) n) :
    (finalHistory n h (zipCountLabels n c w)).map eraseCountMark =
      finalHistory n (h.map eraseCountMark) (zipCountLabels n c (mapPath Prod.fst n w)) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change (finalHistory n ((c.1,w.1)::h) (zipCountLabels n c.2 w.2)).map eraseCountMark=
      finalHistory n ((c.1,w.1.1)::h.map eraseCountMark) (zipCountLabels n c.2 (mapPath Prod.fst n w.2))
    exact ih ((c.1,w.1)::h) c.2 w.2

omit [Fintype X] [Fintype H] [Fintype Y] [DecidableEq X] [DecidableEq A] [DecidableEq Y] in
theorem raw_some_sum_eq (P : FiniteLaw (Option A)) :
    (∑ i,P.mass (some i))=probability P (fun a=>a≠none) := by
  classical
  simp [probability,Fintype.sum_option]

omit [Fintype X] [Fintype H] [Fintype Y] [DecidableEq X] [DecidableEq A] [DecidableEq Y] in
theorem raw_categorical_of_some_masses (P : FiniteLaw (Option A))
    (hs : (∑ i,P.mass (some i))≤1) :
    categoricalHazard (fun i=>P.mass (some i)) (fun i=>P.nonneg (some i)) hs=P := by
  apply eqLaw_of_mass
  funext a
  cases a with
  | some i => rfl
  | none =>
    have hh := P.total
    rw [Fintype.sum_option] at hh
    change 1-(∑ i,P.mass (some i))=P.mass none
    linarith

omit [Fintype X] [Fintype A] [Fintype H] [Fintype Y] [DecidableEq X] [DecidableEq A] [DecidableEq Y] in
def rawCurrentRates (raw : List (C×X)→C→FiniteLaw (Option A))
    (n : ℕ) (h : List (C×X)) (counts : Path C n) (c : C) (w : Path X n) (i : A) : ℝ :=
  (raw (finalHistory n h (zipCountLabels n counts w)) c).mass (some i)

omit [Fintype H] [Fintype Y] [DecidableEq Y] in
def delayedFrozenRawReport (M : List (C×X)→C→FiniteLaw X)
    (g : List (C×X)→C→X→Option A) (raw : List (C×X)→C→FiniteLaw (Option A))
    (h : List (C×(X×Option A))) (n : ℕ) (counts : Path C n) (c : C) :
    FiniteLaw (Path (Option A) n×Option A) :=
  let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
  let Q := fixedCountExplicitUpdates U (1+n) h (appendFrozenTape 1 n counts (c,PUnit.unit))
  mapLaw Q (fun w=>
    let z:=splitFrozenTape 1 n w
    (mapPath Prod.snd n z.1,z.2.1.2))

theorem fixed_count_actual_delayed_report_tv
    (M : List (C×X)→C→FiniteLaw X)
    (g : List (C×X)→C→X→Option A) (raw : List (C×X)→C→FiniteLaw (Option A))
    (J : FiniteLaw H) (n : ℕ) (old : H→List (C×(X×Option A))) (counts : H→Path C n)
    (c : H→C) (x0 : Path X n) (target : A→ℝ)
    (readout : H×(Path (Option A) n×Option A)→Y) (β η : ℝ)
    (hβ : 0≤β) (hβ1 : β≤1)
    (hRawCap : ∀ h u,probability (raw h u) (fun a=>a≠none)≤β)
    (ht : ∀ i,0≤target i) (hT : (∑ i,target i)≤1)
    (hBias : ∀ h,hazardL1 (hazardMean
      (fixedCountExplicitUpdates M n ((old h).map eraseCountMark) (counts h))
      (rawCurrentRates raw n ((old h).map eraseCountMark) (counts h) (c h))) target≤η) :
    let U := fun h=>fixedCountExplicitUpdates (fixedCountCausalMarkKernel M
      (fixedCountMaximalRawAttachment M g raw none)) n (old h) (counts h)
    let R := fun h=>mapLaw (U h) (mapPath Prod.snd n)
    halfMassL1
      (mapLaw (join J (fun h=>delayedFrozenRawReport M g raw (old h) n (counts h) (c h))) readout)
      (mapLaw (join J (fun h=>join (R h) (fun _=>categoricalHazard target ht hT))) readout)≤
      η+4*(n:ℝ)*β^2 := by
  let U := fun h=>fixedCountExplicitUpdates (fixedCountCausalMarkKernel M
    (fixedCountMaximalRawAttachment M g raw none)) n (old h) (counts h)
  let R := fun h=>mapLaw (U h) (fun z=>(mapPath Prod.snd n z,mapPath Prod.fst n z))
  let v := fun h=>rawCurrentRates raw n ((old h).map eraseCountMark) (counts h) (c h)
  have hv : ∀ h w i,0≤v h w i := fun _ _ _=>FiniteLaw.nonneg _ _
  have hCap : ∀ h w,(∑ i,v h w i)≤β := by
    intro h w
    change (∑ i,(raw (finalHistory n ((old h).map eraseCountMark)
      (zipCountLabels n (counts h) w)) (c h)).mass (some i))≤β
    rw [raw_some_sum_eq]
    exact hRawCap _ _
  let actual := fun h=>mapLaw (join (R h)
    (fun zx=>categoricalHazard (v h zx.2) (hv h zx.2) ((hCap h zx.2).trans hβ1))) (fun zxm=>(zxm.1.1,zxm.2))
  have he (h : H) : delayedFrozenRawReport M g raw (old h) n (counts h) (c h)=actual h := by
    unfold delayedFrozenRawReport
    rw [fixed_count_raw_last_step_exact M g raw (old h) n (counts h) (c h)]
    apply finite_law_eq_of_path_means
    intro f
    unfold actual
    rw [pathMean_mapLaw,pathMean_mapLaw,pathMean_join_exact,pathMean_join_exact]
    change pathMean (U h) _ = pathMean (R h) _
    unfold R
    rw [pathMean_mapLaw]
    unfold pathMean
    apply sum_congr rfl
    intro z _
    congr 1
    change pathMean (raw ((finalHistory n (old h) (zipCountLabels n (counts h) z)).map eraseCountMark)
      (c h)) (fun a=>f (mapPath Prod.snd n z,a)) =
      pathMean (categoricalHazard (v h (mapPath Prod.fst n z)) _ _) (fun a=>f (mapPath Prod.snd n z,a))
    rw [erase_final_frozen_marks]
    exact congrArg (fun law=>pathMean law (fun a=>f (mapPath Prod.snd n z,a)))
      (raw_categorical_of_some_masses _ _).symm
  have hI (h : H) : mapLaw (R h) Prod.fst=mapLaw (U h) (mapPath Prod.snd n) := by
    unfold R
    rw [map_comp_law]
    rfl
  have hh := frozen_numeric_rate_to_recent_raw_step_tv M g raw J n old counts x0 v target
    readout β η hβ hβ1 hv hCap hRawCap ht hT hBias
  change halfMassL1 (mapLaw (join J actual) readout)
    (mapLaw (join J (fun h=>join (mapLaw (R h) Prod.fst) (fun _=>categoricalHazard target ht hT))) readout)≤_ at hh
  have hA : actual=(fun h=>delayedFrozenRawReport M g raw (old h) n (counts h) (c h)) :=
    funext (fun h=>(he h).symm)
  have hII : (fun h=>join (mapLaw (R h) Prod.fst) (fun _=>categoricalHazard target ht hT))=
      (fun h=>join (mapLaw (U h) (mapPath Prod.snd n)) (fun _=>categoricalHazard target ht hT)) :=
    funext (fun h=>congrArg (fun P=>join P (fun _=>categoricalHazard target ht hT)) (hI h))
  rw [hA,hII] at hh
  exact hh

#print axioms fixed_count_actual_delayed_report_tv
end
end JSP960.CriticalQuery.Predictable

