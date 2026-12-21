module

public import CriticalQueryArchiveWidth
public import CriticalQueryActualHostBins
public import CriticalQueryBoundedCohortWindows
@[expose] public section

/-!
# Signed raw codegree bin accuracy from the actual archived FIFO tape
The new dependence is exactly an observed parent interval in a real
generation. Perron mixing is applied to a deterministic field after
its genuine chronological score has already been bounded.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V I : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

theorem true_archived_FIFO_bins_on_width (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Queue V) (C : CohortBook Q) (tape : List (Option (V×List V)))
    (hTape : componentBatches C=trailingPops [] tape) (parent : V) (old : List V)
    (hOld : Q.current=parent::old)
    (p ξ ω : ℝ) (φ : V→ℝ) (y : V) (hφnorm : 0<hostDot φ φ) (hω : 0≤ω)
    (hφ : ∀ x, hostStep G p φ x=ξ*φ x)
    (hcontract : ∀ h, hostDot h φ=0 → euclid (hostStep G p h)≤ω*euclid h)
    (s L W : ℕ) (hs : s+1≤C.history.length) (hW : ArchiveWidthCap C W)
    (b ε D δ η : ℝ) (hb : 0≤b) (hε : 0≤ε)
    (hD : 0≤D) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hη : 0≤η) (hη1 : η≤1/2)
    (hdiag : ∀ x, |degreeReal G x-D|≤δ*D) (hNear : ∀ x,|φ x-1|≤η)
    (hRows : ∀ i < s+1,∀ z, |(hostStep G p)^[i] (codegreeResidual G φ y) z|≤b)
    (hSize : ∀ grp,(grp=C.scanned ∨ grp∈C.history)→∀ elem∈grp,elem.2.length≤L)
    (hScore : ∀ i < s+1,∀ done before after,
       (done.length:ℝ)≤(W:ℝ) → tape=before++done.map some++after→
       |weight ((hostStep G p)^[i] (codegreeResidual G φ y)) (childList done)-
        weight ((hostStep G p)^[i+1] (codegreeResidual G φ y)) (parentList done)|≤ε)
    (bins : Finset I) (off len : I→ℕ)
    (hBinWidth : ∑ j∈bins, ((segment (old++Q.next) (off j) (len j)).length:ℝ) ≤ W) :
    let R := ω^(s+1)*(√(Fintype.card V:ℝ)*b)
    let E := (s+1)*(ε+(L:ℝ)*b)+(W:ℝ)*R
    (∑ j∈bins, |weight (fun x=>codegreeOff G x y) (segment (old++Q.next) (off j) (len j)) -
      (D^2/(Fintype.card V:ℝ))*(segment (old++Q.next) (off j) (len j)).length|) ≤
      8*E*bins.card+((24*η*(D^2+3*δ*D^2+2*D)+(3*δ*D^2+2*D))/(Fintype.card V:ℝ))*W := by
  let f := codegreeResidual G φ y
  let T := hostStep G p
  let R := ω^(s+1)*(√(Fintype.card V:ℝ)*b)
  let E := (s+1)*(ε+(L:ℝ)*b)+(W:ℝ)*R
  have hR : 0≤R := by dsimp [R]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have hRows0 (x : V) : |f x|≤b := hRows 0 (by omega) x
  have hTail (z : V) : |T^[s+1] f z|≤R :=
    (centered_iterates_uniform G p ξ ω φ f hω hφ
      (codegreeResidual_orthogonal G φ y hφnorm) hcontract _ z).trans
      (mul_le_mul_of_nonneg_left (euclid_le_sqrt_card f b hb hRows0) (pow_nonneg hω _))
  obtain ⟨hFull,hNext⟩ := actual_deep_cohorts_prefix_on_width Q C tape hTape s L hs
    (fun j=>T^[j] f) b ε R W hb hR hRows hTail hSize
    (fun j hj=>by exact_mod_cast hW j hj) hScore
  have hF : cohortFull C.seed C.history=(parentList C.scanned++[parent])++old := by
    rw [←C.current_full,hOld,List.append_assoc]
    rfl
  have hOldPrefix (k : ℕ) : |weight f (old.take k)| ≤ 2*E := by
    have hs := segment_score_le_two_prefix f (cohortFull C.seed C.history)
      (parentList C.scanned++[parent]).length k E hFull
    have hx : FIFO.segment (cohortFull C.seed C.history) (parentList C.scanned++[parent]).length k=old.take k := by
      rw [hF]
      simp only [FIFO.segment,List.drop_append_of_le_length le_rfl,List.drop_length,List.nil_append]
    rwa [hx] at hs
  have hNextPrefix (k : ℕ) : |weight f (Q.next.take k)| ≤ 2*E := by
    have hh : |weight f (Q.next.take k)|≤E := hNext k
    exact hh.trans (by linarith)
  have h := actual_host_all_bins G φ y D δ η hD hδ hδ1 hη hη1 hdiag hNear old Q.next (2*E) W
    bins off len hOldPrefix hNextPrefix hBinWidth
  exact h.trans_eq (by ring)

#print axioms true_archived_FIFO_bins_on_width
end
end JSP960.CriticalQuery.FixedSample
