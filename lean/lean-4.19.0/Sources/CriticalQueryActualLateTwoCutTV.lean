module

public import CriticalQueryActualLatePositiveCut
@[expose] public section

/-! The old physical tape appears only as a latent mixing law. Once its
recorded marks are copied to the output, the new endpoint is compared
to one common categorical law, not to a law conditioned on host labels. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
theorem map_path_append_frozen_tape {Y : Type*} (f : X→Y)
    (n m : ℕ) (v : Path X n) (w : Path X m) :
    mapPath f (m+n) (appendFrozenTape m n v w)=
      appendFrozenTape m n (mapPath f n v) (mapPath f m w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f v.1,mapPath f (m+n) (appendFrozenTape m n v.2 w))=
      (f v.1,appendFrozenTape m n (mapPath f n v.2) (mapPath f m w))
    rw [ih]

def frozenRawTwoCutView (m n : ℕ) (z : Path (X×Option A) ((1+n)+m)) :
    Path (Option A) (n+m)×Option A :=
  let v := splitFrozenTape (1+n) m z
  let w := splitFrozenTape 1 n v.2
  (appendFrozenTape n m (mapPath Prod.snd m v.1) (mapPath Prod.snd n w.1), w.2.1.2)

theorem fixed_count_two_cut_delayed_tv
    (M : List (C×X)→C→FiniteLaw X)
    (g : List (C×X)→C→X→Option A) (raw : List (C×X)→C→FiniteLaw (Option A))
    (h : List (C×(X×Option A))) (m n : ℕ) (pre : Path C m) (window : Path C n)
    (c : C) (x0 : Path X n) (target : A→ℝ)
    (β η : ℝ) (hβ : 0≤β) (hβ1 : β≤1)
    (hRawCap : ∀ H u,probability (raw H u) (fun a=>a≠none)≤β)
    (ht : ∀ i,0≤target i) (hT : (∑ i,target i)≤1)
    (hBias :
      let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
      ∀ v : Path (X×Option A) m, 0<(fixedCountExplicitUpdates U m h pre).mass v→
        let old := (finalHistory m h (zipCountLabels m pre v)).map eraseCountMark
        hazardL1 (hazardMean (fixedCountExplicitUpdates M n old window)
          (rawCurrentRates raw n old window c)) target≤η) :
    let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
    let Q := fixedCountExplicitUpdates U ((1+n)+m) h
      (appendFrozenTape (1+n) m pre (appendFrozenTape 1 n window (c,PUnit.unit)))
    let P := fixedCountExplicitUpdates U (n+m) h (appendFrozenTape n m pre window)
    halfMassL1 (mapLaw Q (frozenRawTwoCutView m n))
      (join (mapLaw P (mapPath Prod.snd (n+m))) (fun _=>categoricalHazard target ht hT))≤
        η+4*(n:ℝ)*β^2 := by
  classical
  let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
  let J := fixedCountExplicitUpdates U m h pre
  let H := {v : Path (X×Option A) m // 0<J.mass v}
  let old := fun v : Path (X×Option A) m =>finalHistory m h (zipCountLabels m pre v)
  let Q := fixedCountExplicitUpdates U ((1+n)+m) h
    (appendFrozenTape (1+n) m pre (appendFrozenTape 1 n window (c,PUnit.unit)))
  let P := fixedCountExplicitUpdates U (n+m) h (appendFrozenTape n m pre window)
  let ideal := categoricalHazard target ht hT
  let f : Path (X×Option A) m × (Path (Option A) n×Option A)→
      Path (Option A) (n+m)×Option A := fun z=>
    (appendFrozenTape n m (mapPath Prod.snd m z.1) z.2.1,z.2.2)
  have bound := fixed_count_actual_delayed_report_tv M g raw (finitePositiveCut J) n
    (fun v : H=>old v.val) (fun _=>window) (fun _=>c) x0 target (fun z=>f (z.1.val,z.2))
    β η hβ hβ1 hRawCap ht hT (fun v : H=>hBias v.val v.property)
  dsimp only at bound
  have hCutR := map_join_finite_positive_cut J
    (fun v=>delayedFrozenRawReport M g raw (old v) n window c) f
  have hCutI := map_join_finite_positive_cut J
    (fun v=>join (mapLaw (fixedCountExplicitUpdates U n (old v) window)
      (mapPath Prod.snd n)) (fun _=>ideal)) f
  change halfMassL1 _ _≤η+4*(n:ℝ)*β^2 at bound
  rw [hCutR,hCutI] at bound
  have hQ : mapLaw Q (frozenRawTwoCutView m n) =
      mapLaw (join J (fun v=>delayedFrozenRawReport M g raw (old v) n window c)) f := by
    let s := splitFrozenTape (X:=X×Option A) (1+n) m
    let s' := splitFrozenTape (X:=X×Option A) 1 n
    let report := fun z : Path (X×Option A) (1+n) =>
      (mapPath Prod.snd n (s' z).1,(s' z).2.1.2)
    change mapLaw Q ((fun z=>f (z.1,report z.2)) ∘ s)=_
    rw [←map_comp_law,fixed_count_split_frozen_law]
    apply finite_law_eq_of_path_means
    intro F
    rw [pathMean_mapLaw,pathMean_mapLaw,pathMean_join_exact,pathMean_join_exact]
    apply sum_congr rfl
    intro v _
    unfold delayedFrozenRawReport
    rw [pathMean_mapLaw]
    rfl
  have hP : join (mapLaw P (mapPath Prod.snd (n+m))) (fun _=>ideal)=
      mapLaw (join J (fun v=>join (mapLaw (fixedCountExplicitUpdates U n (old v) window)
        (mapPath Prod.snd n)) (fun _=>ideal))) f := by
    apply finite_law_eq_of_path_means
    intro F
    rw [pathMean_join_exact,pathMean_mapLaw]
    let L := fun v=>fixedCountExplicitUpdates U n (old v) window
    let G := fun w=>pathMean ideal (fun a=>F (w,a))
    change pathMean (mapLaw P (mapPath Prod.snd (n+m))) G =_
    rw [pathMean_mapLaw]
    let l := fun z : Path (X×Option A) m×Path (X×Option A) n =>
      G (appendFrozenTape n m (mapPath Prod.snd m z.1) (mapPath Prod.snd n z.2))
    have hl : (G ∘ mapPath Prod.snd (n+m)) = l ∘ splitFrozenTape n m := by
      funext w
      simp only [Function.comp_apply,l]
      have he := (frozenTapeAppendEquiv n m (X:=X×Option A)).apply_symm_apply w
      change appendFrozenTape n m (splitFrozenTape n m w).1 (splitFrozenTape n m w).2=w at he
      conv_lhs => rw [←he,map_path_append_frozen_tape]
    rw [hl,←pathMean_mapLaw,fixed_count_split_frozen_law,pathMean_join_exact,pathMean_join_exact]
    apply sum_congr rfl
    intro v _
    congr 1
    change pathMean (L v) _=pathMean (join (mapLaw (L v) (mapPath Prod.snd n)) (fun _=>ideal)) _
    rw [pathMean_join_exact]
    change pathMean (L v) _=pathMean (mapLaw (L v) (mapPath Prod.snd n))
      (fun w=>pathMean ideal (fun a=>F (f (v,w,a))))
    rw [pathMean_mapLaw]
    rfl
  change halfMassL1 (mapLaw Q _) (join (mapLaw P _) (fun _=>ideal))≤_
  rw [hQ,hP]
  exact bound

#print axioms fixed_count_two_cut_delayed_tv
end
end JSP960.CriticalQuery.Predictable

