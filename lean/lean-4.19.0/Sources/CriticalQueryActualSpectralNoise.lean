module

public import CriticalQueryActualSignedCursorCaps
@[expose] public section

/-! One common good event supplies the full-history old-column score and
all bounded-generation score windows for the actual FIFO. Its probability
cost is simultaneous even when the center or bin is selected adaptively. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
local instance (q : Prop) : Decidable q := Classical.propDecidable q

theorem observable_window_tail {I : Type*} [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (K : ℕ)
    (f : I→V→ℝ) (b v l : ℝ) (W : ℕ) (hb : 0<b) (hv : 0<v) (hW : 0<W)
    (hl : 0≤l) (hlW : l≤v*(W:ℝ)) (hf : ∀ i x,|f i x|≤b) :
    let good := fun h=>BatchScoreCap G v (canonicalSchedule G T h)
    probability (canonicalPathLaw G T K []) (fun tr=>¬(∀ (i : I) (off len : ℕ),
      len≤W → off+len≤K →
      |intervalScalar (innovationOnPath
        (predictableScore G (f i) (canonicalSchedule G T) good) K [] tr)
        off len| ≤ intervalThreshold b v W l)) ≤
      (2*(Fintype.card I:ℝ)*((K:ℝ)+1)^2)*Real.exp (-l) := by
  classical
  dsimp only
  let P := canonicalPathLaw G T K []
  let good := fun h=>BatchScoreCap G v (canonicalSchedule G T h)
  let bad := fun tr : Path (Arrival (V:=V)) K => ∃ (i : I) (off len : ℕ),len≤W ∧ off+len≤K ∧ intervalThreshold b v W l≤
      |intervalScalar (innovationOnPath (predictableScore G (f i) (canonicalSchedule G T) good) K [] tr) off len|
  have hmgf := actual_simultaneous_two_sided_windows G f (canonicalSchedule G T) good b v l W
    hb hv hW hl hlW K [] hf (fun _ h=>h)
  have he : probability P bad=eventMass P bad := by
    unfold probability eventMass
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : bad z
    · rw [ite_eq_left hz]
      rw [ite_eq_left (show ∃ (i : I) (off len : ℕ),len≤W ∧ off+len≤K ∧ intervalThreshold b v W l≤
        |intervalScalar (innovationOnPath (predictableScore G (f i) (canonicalSchedule G T) good) K [] z) off len| from hz)]
    · rw [ite_eq_right hz]
      rw [ite_eq_right (show ¬∃ (i : I) (off len : ℕ),len≤W ∧ off+len≤K ∧ intervalThreshold b v W l≤
        |intervalScalar (innovationOnPath (predictableScore G (f i) (canonicalSchedule G T) good) K [] z) off len| from hz)]
  refine (probability_mono P _ bad (fun tr h=>?_)).trans ?_
  · have hx : ∃ (i : I) (off len : ℕ),len≤W ∧ off+len≤K ∧ intervalThreshold b v W l<
        |intervalScalar (innovationOnPath (predictableScore G (f i) (canonicalSchedule G T) good) K [] tr) off len| := by
      simpa only [not_forall,exists_prop,not_le] using h
    obtain ⟨i,off,len,hW',hEnd,hF⟩ := hx
    exact ⟨i,off,len,hW',hEnd,hF.le⟩
  · rw [he]
    exact hmgf

def trueOldNoiseOK (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (K s : ℕ)
    (u b v l : ℝ) (φ : V→ℝ) (tr : Path (Arrival (V:=V)) K) : Prop := by
  classical
  exact ∀ (y : V) (j : ℕ), j≤K →
    |intervalScalar (innovationOnPath
      (predictableScore G (finitePotential G u (codegreeResidual G φ y) s) (canonicalSchedule G T)
        (fun h=>BatchScoreCap G v (canonicalSchedule G T h))) K [] tr) 0 j| ≤ intervalThreshold b v K l

def trueBinNoiseOK (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (K W s : ℕ)
    (u b v l : ℝ) (φ : V→ℝ) (tr : Path (Arrival (V:=V)) K) : Prop := by
  classical
  exact ∀ (y : V) (j off len : ℕ), j<s+1 → len≤W → off+len≤K →
    |intervalScalar (innovationOnPath
      (predictableScore G ((hostStep G u)^[j] (codegreeResidual G φ y)) (canonicalSchedule G T)
        (fun h=>BatchScoreCap G v (canonicalSchedule G T h))) K [] tr) off len| ≤ intervalThreshold b v W l

theorem actual_spectral_innovation_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (K W s : ℕ)
    (u bOld bBin v l : ℝ) (φ : V→ℝ)
    (hK : 0<K) (hW : 0<W) (hv : 0<v) (hl : 0≤l)
    (hbOld : 0<bOld) (hbBin : 0<bBin) (hlK : l≤v*K) (hlW : l≤v*W)
    (hOld : ∀ y x,|finitePotential G u (codegreeResidual G φ y) s x|≤bOld)
    (hBins : ∀ y j,j<s+1 → ∀ x,|(hostStep G u)^[j] (codegreeResidual G φ y) x|≤bBin) :
    probability (canonicalPathLaw G T K []) (fun tr=>¬trueOldNoiseOK G T K s u bOld v l φ tr ∨
      ¬trueBinNoiseOK G T K W s u bBin v l φ tr) ≤
      2*(Fintype.card V:ℝ)*(s+2)*((K:ℝ)+1)^2*Real.exp (-l) := by
  classical
  let P := canonicalPathLaw G T K []
  let good := fun h=>BatchScoreCap G v (canonicalSchedule G T h)
  let fOld := fun y=>finitePotential G u (codegreeResidual G φ y) s
  let fBins : V×Fin (s+1)→V→ℝ := fun ⟨y,j⟩=>(hostStep G u)^[j.val] (codegreeResidual G φ y)
  have h1 := observable_window_tail G T K fOld bOld v l K hbOld hv hK hl hlK hOld
  have h2 := observable_window_tail G T K fBins bBin v l W hbBin hv hW hl hlW
    (fun y x=>hBins y.1 y.2.val y.2.isLt x)
  dsimp only at h1 h2
  have h1' : probability P (fun tr=>¬trueOldNoiseOK G T K s u bOld v l φ tr)≤
      2*(Fintype.card V:ℝ)*((K:ℝ)+1)^2*Real.exp (-l) := by
    refine (probability_mono P _ _ (fun tr hz hs=>?_)).trans h1
    apply hz
    intro y j hj
    simpa only [Nat.zero_add] using hs y 0 j hj (by simpa only [Nat.zero_add] using hj)
  have h2' : probability P (fun tr=>¬trueBinNoiseOK G T K W s u bBin v l φ tr)≤
      2*(Fintype.card (V×Fin (s+1)):ℝ)*((K:ℝ)+1)^2*Real.exp (-l) := by
    refine (probability_mono P _ _ (fun tr hz hs=>?_)).trans h2
    apply hz
    intro y j off len hj hW' hK'
    exact hs (y,⟨j,hj⟩) off len hW' hK'
  have hFinal := (probability_union_le P _ _).trans (add_le_add h1' h2')
  refine hFinal.trans_eq ?_
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

#print axioms actual_spectral_innovation_tail
end
end JSP960.CriticalQuery.FixedSample
