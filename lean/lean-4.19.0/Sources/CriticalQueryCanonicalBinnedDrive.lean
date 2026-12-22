module

public import CriticalQueryActualCanonicalArchive
public import CriticalQueryObservedIntervalMGF
public import CriticalQueryBoundedArchivedBins
@[expose] public section

/-!
# Pointwise signed drive for the real canonical cohort tape
All quantities in the drift are evaluated at the actual pre-read cursor;
the interval innovation is exactly the one with the proved uniform tail.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def signedCursorDrift (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (p b : ℝ) : ℝ :=
  match T.state.queue.current with
  | [] => 0
  | x::_ =>
    let q : ℝ := (T.quota:ℝ)/T.state.unseen.card
    let F := hostHits G x T.state.unseen
    (|q-p| * degreeReal G x+q*(((neighbors G x)\F).card:ℝ))*b

theorem canonical_stamp_signed_drive (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (z : Arrival (V:=V)) (y : V) (born : List V)
    (hStamp : canonicalStamp T z=some (y,born))
    (hPos : 0<(arrivalLaw G (canonicalArrival T)).mass z)
    (g : V→ℝ) (p b : ℝ) (hb : ∀ v,|g v|≤b) :
    |(weight g born-hostStep G p g y)-canonicalCenteredScore G g (canonicalArrival T) z|
      ≤signedCursorDrift G T p b := by
  cases hQ : T.state.queue.current with
  | nil => simp [canonicalStamp,hQ] at hStamp
  | cons x rest =>
    have hMode : canonicalArrival T=.pop x T.state.unseen T.quota T.valid := by
      simp [canonicalArrival,hQ]
    rw [hMode] at hPos
    obtain ⟨S,_,rfl⟩ := pop_payload_positive G x T.state.unseen T.quota T.valid z hPos
    let F := hostHits G x T.state.unseen
    let H := S∩F
    have hPair : x=y ∧ H.toList=born := by simpa [canonicalStamp,hQ,F,H] using hStamp
    rcases hPair with ⟨rfl,rfl⟩
    have hF : F⊆neighbors G x := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    rw [hMode]
    simp only [canonicalCenteredScore,retainedPayload,signedCursorDrift,hQ]
    rw [actual_centered_score_as_sets _ _ _ _ _ inter_subset_right,
      fifo_weight_finset _ _ H.nodup_toList,toList_toFinset]
    let q : ℝ := (T.quota:ℝ)/T.state.unseen.card
    have h := restricted_field_drift F (neighbors G x) hF g b q p (fun v _=>hb v) (by dsimp [q]; positivity)
    change |((∑ v∈H,g v)-p*(∑ v∈neighbors G x,g v))-
      ((∑ v∈H,g v)-q*(∑ v∈F,g v))|≤_
    have he : ((∑ v∈H,g v)-p*(∑ v∈neighbors G x,g v))-
        ((∑ v∈H,g v)-q*(∑ v∈F,g v)) = q*(∑ v∈F,g v)-p*(∑ v∈neighbors G x,g v) := by ring
    rw [he]
    exact h

theorem canonical_path_read_is_positive (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n : ℕ) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) n)
    (hPos : 0<(canonicalPathLaw G T n hs).mass tr) (i : Fin n) :
    0<(arrivalLaw G (canonicalSchedule G T (pathReadAt n hs tr i).1)).mass
      (pathReadAt n hs tr i).2 := by
  induction n generalizing hs with
  | zero => exact i.elim0
  | succ n ih =>
    let p := arrivalLaw G (canonicalSchedule G T hs)
    let Q := canonicalPathLaw G T n (tr.1::hs)
    change 0<p.mass tr.1*Q.mass tr.2 at hPos
    refine Fin.cases ?_ (fun j=>?_) i
    · exact pos_of_mul_pos_left hPos (Q.nonneg _)
    · simpa only [pathReadAt,Fin.cases_succ] using
        ih (tr.1::hs) tr.2 (pos_of_mul_pos_right hPos (p.nonneg _)) j

theorem canonical_archive_interval_drive (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n : ℕ) (tr : Path (Arrival (V:=V)) n)
    (hPos : 0<(canonicalPathLaw G T n []).mass tr)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (g : V→ℝ) (p b d E W : ℝ) (hb : ∀ v,|g v|≤b) (hd : 0≤d)
    (hGood : ∀ i : Fin n,good (pathReadAt n [] tr i).1)
    (hD : ∀ i : Fin n,signedCursorDrift G (canonicalHistory G T (pathReadAt n [] tr i).1) p b≤d)
    (hStat : ∀ (off len : ℕ), (len:ℝ)≤W → off+len≤n →
      |intervalScalar (innovationOnPath (predictableScore G g (canonicalSchedule G T) good)
        n [] tr) off len|≤E)
    (done : CohortBatches V) (before after : List (Option (V×List V)))
    (hLen : (done.length:ℝ)≤W)
    (hTape : canonicalCohortTrace G T (pathPayloads n tr)=before++done.map some++after) :
    |weight g (childList done)-weight (hostStep G p g) (parentList done)|≤E+W*d := by
  let zs := canonicalCohortTrace G T (pathPayloads n tr)
  let I := innovationOnPath (predictableScore G g (canonicalSchedule G T) good) n [] tr
  have hz : zs.length=n :=
    (canonicalCohortTrace_length G T _).trans (pathPayloads_length_at n tr)
  apply true_interval_signed_drive g (hostStep G p g) zs I d E W hd
    (fun i pair h => ?_) (fun off len hL hN => hStat off len hL (hz ▸ hN)) done before after hLen hTape
  have hi : i<n := by rw [←hz]; exact List.getElem?_eq_some_iff.mp h |>.choose
  let j : Fin n := ⟨i,hi⟩
  have hStamp := canonical_cohort_stamp_is_path_read G T n [] tr j
  change zs[i]?=_ at hStamp
  rw [h] at hStamp
  have hStep := canonical_stamp_signed_drive G _ _ pair.1 pair.2 (Option.some.inj hStamp).symm
    (canonical_path_read_is_positive G T n [] tr hPos j) g p b hb
  have hI : I i=canonicalCenteredScore G g (canonicalArrival
      (canonicalHistory G T (pathReadAt n [] tr j).1)) (pathReadAt n [] tr j).2 := by
    simp only [I,innovationOnPath,dite_eq_left hi,predictableScore,ite_eq_left (hGood j),canonicalSchedule,j]
  rw [hI]
  exact hStep.trans (hD j)

#print axioms canonical_archive_interval_drive

variable [Nonempty V]
variable {I : Type*}

theorem actual_canonical_binned_rate_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n : ℕ) (tr : Path (Arrival (V:=V)) n)
    (hPos : 0<(canonicalPathLaw G T n []).mass tr)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (hGood : ∀ i : Fin n,good (pathReadAt n [] tr i).1)
    (Q : Queue V) (C : CohortBook Q)
    (hTape : componentBatches C=trailingPops [] (canonicalCohortTrace G T (pathPayloads n tr)))
    (parent : V) (old : List V) (hOld : Q.current=parent::old)
    (p ξ ω : ℝ) (φ : V→ℝ) (y : V) (hφnorm : 0<hostDot φ φ) (hω : 0≤ω)
    (hφ : ∀ x, hostStep G p φ x=ξ*φ x)
    (hcontract : ∀ h, hostDot h φ=0 → euclid (hostStep G p h)≤ω*euclid h)
    (s L W : ℕ) (hs : s+1≤C.history.length) (hW : ArchiveWidthCap C W)
    (b d M D δ η : ℝ) (hb : 0≤b) (hd : 0≤d) (hM : 0≤M)
    (hD : 0≤D) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hη : 0≤η) (hη1 : η≤1/2) (hdiag : ∀ x, |degreeReal G x-D|≤δ*D) (hNear : ∀ x,|φ x-1|≤η)
    (hRows : ∀ j < s+1,∀ z, |(hostStep G p)^[j] (codegreeResidual G φ y) z|≤b)
    (hSize : ∀ grp,(grp=C.scanned ∨ grp∈C.history)→∀ elem∈grp,elem.2.length≤L)
    (hDrift : ∀ i : Fin n,signedCursorDrift G (canonicalHistory G T (pathReadAt n [] tr i).1) p b≤d)
    (hStat : ∀ j<s+1,∀ (off len : ℕ), (len:ℝ)≤(W:ℝ) → off+len≤n →
      |intervalScalar (innovationOnPath
        (predictableScore G ((hostStep G p)^[j] (codegreeResidual G φ y)) (canonicalSchedule G T) good)
        n [] tr) off len|≤M)
    (bins : Finset I) (off len : I→ℕ)
    (hBinWidth : ∑ j∈bins, ((segment (old++Q.next) (off j) (len j)).length:ℝ) ≤ W) :
    let R := ω^(s+1)*(√(Fintype.card V:ℝ)*b)
    let E := (s+1)*(M+(W:ℝ)*d+(L:ℝ)*b)+(W:ℝ)*R
    (∑ j∈bins, |weight (fun x=>codegreeOff G x y) (segment (old++Q.next) (off j) (len j)) -
      (D^2/(Fintype.card V:ℝ))*(segment (old++Q.next) (off j) (len j)).length|) ≤
      8*E*bins.card+((24*η*(D^2+3*δ*D^2+2*D)+(3*δ*D^2+2*D))/(Fintype.card V:ℝ))*W := by
  apply true_archived_FIFO_bins_on_width G Q C _ hTape parent old hOld p ξ ω φ y hφnorm hω hφ hcontract
    s L W hs hW b (M+(W:ℝ)*d) D δ η hb (by positivity) hD hδ hδ1 hη hη1
    hdiag hNear hRows hSize _ bins off len hBinWidth
  intro j hj done before after hLen hEq
  have h := canonical_archive_interval_drive G T n tr hPos good ((hostStep G p)^[j] (codegreeResidual G φ y))
    p b d M (W:ℝ) (hRows j hj) hd hGood hDrift (hStat j hj) done before after hLen hEq
  simpa only [Function.iterate_succ_apply'] using h

#print axioms actual_canonical_binned_rate_bound

end
end JSP960.CriticalQuery.FixedSample
