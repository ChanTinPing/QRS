module

public import BookSingleSurvivalLiveLong
@[expose] public section

/-! # An explicit finite score for each one/two-tip marked pair -/
namespace JSP960.BookSingleSurvival.PairScore
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival JSP960.BookPrivateCavity
open Catalog Eager Replay PriorCompetition SeedAndAncestors PathLayout PreparedCalibration
open FirstKeep ConcreteBlocks MarkedReplay MarkedCover MarkedLoss FixedGate CodeEvent LiveLong
open ContinuousConditioning OffPathEnvelope WitnessMass
open scoped ENNReal BigOperators List
universe u
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem real_measure_union_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (A B : Set X) :
    (ν (A ∪ B)).toReal ≤ (ν A).toReal + (ν B).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top ν A,measure_ne_top ν B⟩) (measure_union_le A B)
  rwa [ENNReal.toReal_add (measure_ne_top ν A) (measure_ne_top ν B)] at h

theorem real_measure_iUnion_le {X I : Type*} [MeasurableSpace X] [Fintype I]
    (ν : Measure X) [IsFiniteMeasure ν] (A : I → Set X) :
    (ν (⋃ i, A i)).toReal ≤ ∑ i, (ν (A i)).toReal := by
  classical
  have h := measure_iUnion_le (μ:=ν) A
  rw [tsum_fintype] at h
  have htop : (∑ i, ν (A i)) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top ν (A i))
  have hh := ENNReal.toReal_mono htop h
  rwa [ENNReal.toReal_sum (fun i _ => measure_ne_top ν (A i))] at hh

def clockCoef (D : ℝ) (a b c : ℕ) : ℝ :=
  ((scale D)^3 * (2*timeBudget D)^(a+b+c)) /
    ((3:ℝ)/4)^2 / ((a.factorial:ℝ)*(b.factorial:ℝ)*(c.factorial:ℝ))

def isLive {n v₀ a b c : Nat} (code : Code n v₀ a b c)
    (physical : Fin 4 → Finset Edge) (seed : Finset Edge) (labels : Fin v₀ → Nat)
    (g : Graph) : Prop :=
  Enabled code physical seed labels ∧ guard code physical seed labels ⊆ g.toFinset

theorem fixed_gate_clock_score
    {Root : Type u} [Fintype Root] [DecidableEq Root]
    {g : Graph} {os : List Offer} {L n v₀ a b c : ℕ}
    (code : Code n v₀ a b c) (physical : Fin 4 → Finset Edge)
    (seed : Finset Edge) (labels : Fin v₀ → Nat)
    (roots : Fin 4 → Root) (focus : Root → Finset (HostEdge g)) (tags : List Root)
    (fuel d : Nat) (hCap : fuel ≤ L+1) (t cutoff : ℝ) {D : ℝ} (hD : 0 < D)
    (hw : ∀ T ∈ os, Eligible g T)
    (hReg : ∀ i, Regular (physicalCall (rootCall (L:=L) (os:=os) (roots i) (focus (roots i)))))
    (hCal : ∀ X : Layout Root os L, code.Fits roots focus X →
      CanRealize X focus fuel d t → SiteCalibrated X focus D fuel)
    (hKeep : ∀ i : Owner Root os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep tags focus (fuel-1) cutoff i)) :
    (afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i)
      (blockKeep tags focus (fuel-1) cutoff)
      (guardedEvent code physical seed labels roots focus fuel d hCap t)).toReal ≤
      if isLive code physical seed labels g then clockCoef D a b c else 0 := by
  classical
  unfold isLive guardedEvent
  split
  · exact chosen_code_mass code roots focus tags fuel d hCap t cutoff hD hw hReg hCal hKeep
  · simp

variable {J : Type u} [Fintype J] [DecidableEq J]
variable {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _

def seedExtra (g : Graph) (seed : Finset Edge) (U : Finset Nat) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ edge x y ∈ g.toFinset ∧ edge x y ∉ seed

/-- The finite loss is a sum of predeterminable static prefix
indicators with explicit weights, plus the marked-seed indicator
times the long-path tail. There is no conditional second moment
or hypothesis of independent book queries in this step. -/
theorem marked_pair_score
    (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (hBook : ∀ r, watchedEdge u v tip r ∈ g.toFinset)
    (r s : Tags J) (fuel d n B : ℕ) (hCap : fuel ≤ L+1) (hd : d ≤ L+1) (t : ℝ)
    (hw : ∀ T ∈ os.toFinset, Eligible g T) {D : ℝ} (hD : 0 < D)
    (hB : ∀ e : HostEdge g, ((physicalCatalog g os.toFinset hw).offers e).card ≤ B)
    (hCal : ∀ X : Layout (Tags J) os L,
      (X.stem++X.left).length ≤ d → (X.stem++X.right).length ≤ d →
      ∀ get : Address (Tags J) g os L → ℝ,
      pathConditions get fuel (rootCall X.r (realRootFocus u v tip hBook X.r)) t (X.stem++X.left) →
      pathConditions get fuel (rootCall X.s (realRootFocus u v tip hBook X.s)) t (X.stem++X.right) →
      SiteCalibrated X (realRootFocus u v tip hBook) D fuel)
    (hKeep : ∀ i : Owner (Tags J) os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep allTags (realRootFocus u v tip hBook) (fuel-1) t i)) :
    let T : Finset J := {r.2,s.2}
    let seed := markedSeed u v tip T
    let U := markedVerts u v tip T
    let physical : Fin 4 → Finset Edge := fun i => {watchedEdge u v tip (indexedRoots r s i)}
    let labels := markedLabels u v huv tip hInj away T
    let ν := afterAll (fun i : Owner (Tags J) os => law (g:=g) (L:=L) i)
      (blockKeep allTags (realRootFocus u v tip hBook) (fuel-1) t)
    (ν (markedPairEvent u v huv tip hInj away hBook r s fuel d n hCap t)).toReal ≤
      2 * (((scale D)^3/((3:ℝ)/4)^2) * coeff (4*(B:ℝ)*timeBudget D) d) +
      (if seedExtra g seed U then 1 else 0) +
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ code : Code n (T.card+2) a.1 b.1 c.1,
        if isLive code physical seed labels g then clockCoef D a.1 b.1 c.1 else 0 := by
  classical
  dsimp only
  let f := realRootFocus u v tip hBook
  let T : Finset J := {r.2,s.2}
  let seed := markedSeed u v tip T
  let U := markedVerts u v tip T
  let physical : Fin 4 → Finset Edge := fun i => {watchedEdge u v tip (indexedRoots r s i)}
  let labels := markedLabels u v huv tip hInj away T
  let ν := afterAll (fun i : Owner (Tags J) os => law (g:=g) (L:=L) i)
    (blockKeep allTags f (fuel-1) t)
  let A := LongBin.deepUnrestricted (os:=os) (L:=L) r f fuel t d
  let B' := LongBin.deepUnrestricted (os:=os) (L:=L) s f fuel t d
  let C : Set (∀ i : Owner (Tags J) os, TapeAt (g:=g) (L:=L) i) := if seedExtra g seed U then univ else ∅
  let E (a b c : Fin d) (code : Code n (T.card+2) a.1 b.1 c.1) :=
    guardedEvent (os:=os) code physical seed labels (indexedRoots r s) f fuel d hCap t
  let S := ⋃ a, ⋃ b, ⋃ c, ⋃ code, E a b c code
  let Q := ((scale D)^3/((3:ℝ)/4)^2) * coeff (4*(B:ℝ)*timeBudget D) d
  have hRet : ∀ i : Owner (Tags J) os, law (g:=g) (L:=L) i
      (blockKeep allTags f (fuel-1) t i) ≠ 0 := fun i =>
    ((ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 3/4)).trans_le (hKeep i)).ne'
  let : IsProbabilityMeasure ν := afterAll_probability _ hRet
  have hWhole : markedPairEvent (os:=os) u v huv tip hInj away hBook r s fuel d n hCap t ⊆
      ((A ∪ B') ∪ C) ∪ S := by
    intro x hx
    rcases hx with h|h|h|⟨a,b,c,code,h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · have hh : seedExtra g seed U := h
      exact Or.inl (Or.inr (by simp only [C,ite_eq_left hh,Set.mem_univ]))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,
          Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨code,h⟩⟩⟩⟩)
  have hDeep (j : Tags J) : (ν (LongBin.deepUnrestricted j f fuel t d)).toReal ≤ Q := by
    apply deep_live_unrestricted_mass_real hw j allTags f fuel hCap t t hD d hd
      (watchedCall_regular u v tip j (hBook j)) B hB _ hKeep
    intro p hp hh
    obtain ⟨get,hp'⟩ := hh
    let X := LongBin.singleLayout (L:=L) j p ((LongBin.route_length _ _ _ hp).trans_le hd)
    have hh : p.length = d := LongBin.route_length _ _ _ hp
    have hRight : pathConditions get fuel (rootCall (L:=L) j (f j)) t [] := by
      cases fuel <;> trivial
    exact hCal X (by exact hh.le) (by change 0 ≤ d; omega) get hp' hRight
  have hShort (a b c : Fin d) (code : Code n (T.card+2) a.1 b.1 c.1) :
      (ν (E a b c code)).toReal ≤ (if isLive code physical seed labels g then
        clockCoef D a.1 b.1 c.1 else 0) := by
    apply fixed_gate_clock_score code physical seed labels (indexedRoots r s) f allTags fuel d hCap t t hD
      (fun T hT => hw T (List.mem_toFinset.mpr hT))
      (fun i => watchedCall_regular u v tip _ (hBook _)) _ hKeep
    intro X _ hReal
    obtain ⟨hl,hr,get,hL,hR⟩ := hReal
    exact hCal X hl.le hr.le get hL hR
  have hC : (ν C).toReal = (if seedExtra g seed U then 1 else 0) := by
    by_cases h : seedExtra g seed U <;> simp [C,h]
  have hS :
      (ν S).toReal ≤ ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ code : Code n (T.card+2) a.1 b.1 c.1,
        if isLive code physical seed labels g then clockCoef D a.1 b.1 c.1 else 0 := by
    apply (real_measure_iUnion_le ν _).trans
    apply Finset.sum_le_sum
    intro a _
    apply (real_measure_iUnion_le ν _).trans
    apply Finset.sum_le_sum
    intro b _
    apply (real_measure_iUnion_le ν _).trans
    apply Finset.sum_le_sum
    intro c _
    exact (real_measure_iUnion_le ν _).trans (Finset.sum_le_sum (fun code _ => hShort a b c code))
  have hBound := (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hWhole)).trans
      ((real_measure_union_le ν _ _).trans (add_le_add_left
        ((real_measure_union_le ν _ _).trans (add_le_add_left
          (real_measure_union_le ν A B') _)) _))
  rw [hC] at hBound
  have hA : (ν A).toReal ≤ Q := hDeep r
  have hB' : (ν B').toReal ≤ Q := hDeep s
  have hsum := add_le_add (add_le_add_left (add_le_add hA hB') (if seedExtra g seed U then 1 else 0)) hS
  rw [← two_mul] at hsum
  exact hBound.trans hsum

/-- Host-visible deterministic score bought by marked_pair_score.
This expression is suitable for averaging over a genuine random
prefix using one fixed positive support for each nonzero code. -/
def markedRisk (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (r s : Tags J) (g : Graph) (d n B : ℕ) (D : ℝ) : ℝ :=
  let T : Finset J := {r.2,s.2}
  let seed := markedSeed u v tip T
  let U := markedVerts u v tip T
  let physical : Fin 4 → Finset Edge := fun i => {watchedEdge u v tip (indexedRoots r s i)}
  let labels := markedLabels u v huv tip hInj away T
  2 * (((scale D)^3/((3:ℝ)/4)^2) * coeff (4*(B:ℝ)*timeBudget D) d) +
    (if seedExtra g seed U then 1 else 0) +
     ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ code : Code n (T.card+2) a.1 b.1 c.1,
       if isLive code physical seed labels g then clockCoef D a.1 b.1 c.1 else 0

/-- A true fixed-host ranked terminal book bound with the entire
explicit finite witness-loss expression, not an assumed unexplained
relative error. Only common cavity calibration and host count
hypotheses remain. The outer annealed argument may average this
expression separately over marked supports. -/
theorem actual_terminal_with_marked_risk {m : ℕ}
    (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (hBook : ∀ r, watchedEdge u v tip r ∈ g.toFinset)
    (gN : g.Nodup) (e : Fin m ≃ OfferType os)
    (fuel d n B : ℕ) (hf : fuel ≤ L) (hfr : m ≤ fuel+1) (hd : d ≤ L+1)
    (hw : ∀ T ∈ os.toFinset, Eligible g T) {D : ℝ} (hD : 0 < D)
    (hVert : ∀ T ∈ os, ∀ x ∈ faceVerts T, x < n)
    (hB : ∀ e : HostEdge g, ((physicalCatalog g os.toFinset hw).offers e).card ≤ B)
    (hCal : ∀ X : Layout (Tags J) os L,
      (X.stem++X.left).length ≤ d → (X.stem++X.right).length ≤ d →
      ∀ get : Address (Tags J) g os L → ℝ,
      pathConditions get (fuel+1) (rootCall X.r (realRootFocus u v tip hBook X.r)) 1 (X.stem++X.left) →
      pathConditions get (fuel+1) (rootCall X.s (realRootFocus u v tip hBook X.s)) 1 (X.stem++X.right) →
      SiteCalibrated X (realRootFocus u v tip hBook) D (fuel+1))
    (hKeep : ∀ i : Owner (Tags J) os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep allTags (realRootFocus u v tip hBook) fuel 1 i)) :
    let I := ((Measure.pi (fun i : Owner (Tags J) os => law (g:=g) (L:=L) i))
      (allKeep (blockKeep allTags (realRootFocus u v tip hBook) fuel 1))).toReal
    let A := ∑ r : Tags J, ∑ s : Tags J, markedRisk u v huv tip hInj away r s g d n B D
    I * (1 - A) ≤ CodegreeMomentAssembly.prob (RemovalTerminalLaw.rankOutcomeLaw e)
      (fun rank => RealRankBridge.terminalTest u v tip (RemovalTerminalLaw.terminalGraph g Subtype.val rank)) := by
  classical
  intro I A
  let ret := blockKeep (L:=L) (os:=os) allTags (realRootFocus u v tip hBook) fuel 1
  let ν := afterAll (fun i : Owner (Tags J) os => law (g:=g) (L:=L) i) ret
  have hRet (i : Owner (Tags J) os) : law (g:=g) (L:=L) i (ret i) ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 3/4)).trans_le (hKeep i)).ne'
  let : IsProbabilityMeasure ν := afterAll_probability ret hRet
  have hPair (r s : Tags J) :
      (ν (markedPairEvent (os:=os) u v huv tip hInj away hBook r s (fuel+1) d n
        (Nat.succ_le_succ hf) 1)).toReal ≤ markedRisk u v huv tip hInj away r s g d n B D := by
    exact marked_pair_score u v huv tip hInj away hBook r s (fuel+1) d n B
      (Nat.succ_le_succ hf) hd 1 hw hD hB hCal hKeep
  have hSum : (∑ r : Tags J, ∑ s : Tags J,
      ν (markedPairEvent (os:=os) u v huv tip hInj away hBook r s (fuel+1) d n
        (Nat.succ_le_succ hf) 1)).toReal ≤ A := by
    have hR (r : Tags J) : (∑ s : Tags J,
      ν (markedPairEvent (os:=os) u v huv tip hInj away hBook r s (fuel+1) d n
        (Nat.succ_le_succ hf) 1)) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top ν _)
    rw [ENNReal.toReal_sum (fun r _ => hR r)]
    apply Finset.sum_le_sum
    intro r hr
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top ν _)]
    exact Finset.sum_le_sum (fun s _ => hPair r s)
  have hA : 0 ≤ A := ENNReal.toReal_nonneg.trans hSum
  by_cases hSmall : A ≤ 1
  · have hb : ENNReal.ofReal A ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hSmall
    have hExact : ENNReal.ofReal A ≠ ⊤ := ENNReal.ofReal_ne_top
    have hFinite : (∑ r : Tags J, ∑ s : Tags J,
      ν (markedPairEvent (os:=os) u v huv tip hInj away hBook r s (fuel+1) d n
        (Nat.succ_le_succ hf) 1)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top ν _))
    have hgBudget : (∑ r : Tags J, ∑ s : Tags J,
      ν (markedPairEvent (os:=os) u v huv tip hInj away hBook r s (fuel+1) d n
        (Nat.succ_le_succ hf) 1)) ≤ ENNReal.ofReal A := by
      apply (ENNReal.toReal_le_toReal hFinite hExact).mp
      simpa only [ENNReal.toReal_ofReal hA] using hSum
    have hr := RealRankBridge.ranked_terminal_book_lower
      (fun T hT => hw T (List.mem_toFinset.mpr hT)) gN e u v huv tip hInj away hBook
      fuel d n hf hfr hVert hRet _ hb hgBudget
    simpa only [ENNReal.toReal_ofReal hA] using hr
  · have hO : I * (1-A) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (by linarith)
    apply hO.trans
    unfold CodegreeMomentAssembly.prob
    apply Finset.sum_nonneg
    intro q hq
    refine mul_nonneg ((RemovalTerminalLaw.rankOutcomeLaw e).weight_nonneg q hq) ?_
    unfold CodegreeMomentAssembly.bit
    split <;> norm_num

end
end JSP960.BookSingleSurvival.PairScore

