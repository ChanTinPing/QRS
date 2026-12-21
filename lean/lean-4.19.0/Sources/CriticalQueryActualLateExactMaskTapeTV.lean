module

public import CriticalQueryActualLateWholeRawTV
public import CriticalQueryActualLateExactSetRaw
public import CriticalQueryActualLateReferenceMarkTapeTV
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
theorem frozen_map_path_comp {U V Z : Type*} (f : U→V) (g : V→Z)
    (n : ℕ) (z : Path U n) :
    mapPath g n (mapPath f n z)=mapPath (g∘f) n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (g (f z.1),mapPath g n (mapPath f n z.2)) =
      (g (f z.1),mapPath (g∘f) n z.2)
    rw [ih]

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
theorem exact_row_half_mass_symmetry {Y : Type*} [Fintype Y] (P Q : FiniteLaw Y) :
    halfMassL1 P Q=halfMassL1 Q P := by simp only [halfMassL1,abs_sub_comm]

/-- All three changes of law, with an exact set of literal edge
endpoints in the output (not a count by bins). This is deliberately
quenched on a fixed count calendar. The physical bills can be verified
only on positive histories, and short window rates are conditional on
the earlier physical tape, not on recent mark outcomes. -/
theorem fixed_count_exact_masked_adjacency_tape_tv
    (M : List (C×X)→C→FiniteLaw X)
    (G : List (C×X)→C→X→Finset A) (raw : List (C×X)→C→FiniteLaw (Option A))
    (h : List (C×(X×Option A))) (c : ℕ→C) (T : ℕ)
    (K : ∀ k,FrozenRawCalendarCut (chronologicalFixedCounts c k))
    (S : ℕ→Finset A) (x0 : ∀ k,Path X (K k).recent)
    (β q : ℝ) (η : ℕ→ℝ) (hβ : 0≤β) (hβ1 : β≤1)
    (hq : 0≤q) (hq1 : q≤1) (hs : ∀ k,(∑ _i : ↥(S k),q)≤1)
    (hRaw : ∀ H a,probability (raw H a) (fun z=>z≠none)≤β)
    (hBias :
      let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M
        (fun h c z=>soleMark (G h c z)) raw none)
      ∀ k<T,∀ z : Path (X×Option A) (K k).early,
        0<(fixedCountExplicitUpdates U (K k).early h (K k).older).mass z→
        let s := (finalHistory (K k).early h (zipCountLabels (K k).early (K k).older z)).map eraseCountMark
        hazardL1 (hazardMean (fixedCountExplicitUpdates M (K k).recent s (K k).window)
          (rawCurrentRates raw (K k).recent s (K k).window (c k)))
          (maskedOrdinalRates (S k) (fun _=>q))≤η k)
    (B D : List (C×X)→C→ℝ)
    (hB : ∀ h c,halfMassL1 (mapLaw (M h c) (G h c)) (mapLaw (raw h c) singletonMark)≤B h c)
    (hD : ∀ h c,markMultiWeight (mapLaw (M h c) (G h c))≤D h c) :
    let p := chronologicalFixedCounts c T
    let P := fixedCountExplicitUpdates M T (h.map eraseCountMark) p
    let trueTape := mapLaw P (fun w=>mapPath Prod.snd T
      (fixedCountStampedTruth G T (h.map eraseCountMark) p w))
    let ref := fun k=>mapLaw (iidExactMarkSet (A:=↥(S k)) q hq hq1)
      (fun z=>z.map (Function.Embedding.subtype (fun a=>a∈S k)))
    halfMassL1 trueTape (fixedIndependentMarkProduct ref T)≤
      (fixedCountExpectedMarkDebt M B T (h.map eraseCountMark) p+
        fixedCountExpectedMarkDebt M D T (h.map eraseCountMark) p)+
        (∑ k∈range T,(η k+4*((K k).recent:ℝ)*β^2))+
        (∑ k∈range T,(3/2)*(((S k).card:ℝ)*q)^2) := by
  let p := chronologicalFixedCounts c T
  let P := fixedCountExplicitUpdates M T (h.map eraseCountMark) p
  let g := fun h c z=>soleMark (G h c z)
  let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
  let rawTape := frozenCausalRawLaw M g raw h c T
  let R := mapLaw rawTape (mapPath singletonMark T)
  let target := fun k=>maskedOrdinalRates (S k) (fun _=>q)
  have hTarget (k : ℕ) (i : A) : 0≤target k i :=
    masked_ordinal_rate_nonneg (S k) (fun _=>q) (fun _=>hq) i
  have hTotal (k : ℕ) : (∑ i,target k i)≤1 :=
    (sum_masked_ordinal_rates (S k) (fun _=>q)).trans_le (hs k)
  let ideal := fun k=>categoricalHazard (target k) (hTarget k) (hTotal k)
  let I := mapLaw (fixedIndependentMarkProduct ideal T) (mapPath singletonMark T)
  let ref := fun k=>mapLaw (iidExactMarkSet (A:=↥(S k)) q hq hq1)
    (fun z=>z.map (Function.Embedding.subtype (fun a=>a∈S k)))
  let F := mapLaw P (fun w=>mapPath Prod.snd T
    (fixedCountStampedTruth G T (h.map eraseCountMark) p w))
  have hStepA : halfMassL1 F R ≤
      fixedCountExpectedMarkDebt M B T (h.map eraseCountMark) p+
        fixedCountExpectedMarkDebt M D T (h.map eraseCountMark) p := by
    have H := (halfMassL1_mapLaw_contraction _ _ (mapPath Prod.snd T)).trans
      (fixed_count_exact_sets_to_causal_raw_tv M G raw B D hB hD T h p)
    rw [map_comp_law,map_comp_law] at H
    unfold R rawTape frozenCausalRawLaw
    rw [map_comp_law]
    change halfMassL1 F (mapLaw (fixedCountExplicitUpdates U T h p) _)≤_
    have he : mapPath Prod.snd T ∘ mapPath (fun z : X×Option A=>(z.1,singletonMark z.2)) T=
        mapPath singletonMark T ∘ mapPath Prod.snd T := by
      funext z
      simp only [Function.comp_apply,frozen_map_path_comp]
      rfl
    rwa [he] at H
  have hStepB : halfMassL1 R I≤∑ k∈range T,(η k+4*((K k).recent:ℝ)*β^2) :=
    (halfMassL1_mapLaw_contraction _ _ _).trans
      (full_frozen_raw_marks_tv_from_calendar_cuts M g raw h c T K x0 β η target hβ hβ1 hRaw hTarget hTotal hBias)
  have hStepC : halfMassL1 I (fixedIndependentMarkProduct ref T)≤
      ∑ k∈range T,(3/2)*(((S k).card:ℝ)*q)^2 := by
    rw [exact_row_half_mass_symmetry]
    exact masked_reference_tape_to_categorical S q hq hq1 hs T
  exact (halfMassL1_triangle F I _).trans (add_le_add
    ((halfMassL1_triangle F R I).trans (add_le_add hStepA hStepB)) hStepC)

#print axioms fixed_count_exact_masked_adjacency_tape_tv
end
end JSP960.CriticalQuery.Predictable

