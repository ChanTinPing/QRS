module

public import CriticalQueryReferenceFIFOCapAgreement
public import CriticalQueryReferenceFIFOLateDensity
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def referenceCriticalCappedFIFO (R : Finset V) (K : ℕ) :=
  referenceFIFO R R.toList (2*K+1)

def referenceCriticalStoppedTape (R : Finset V) (K : ℕ) (x : Finset V→Bool) :=
  referenceStoppedTape (referenceCriticalCappedFIFO R K) (referenceProcessedLateEmpty K)
    (referenceProcessedHorizon R K) x refFIFOStart

def referenceCriticalStopMiss (R : Finset V) (K : ℕ) (x : Finset V→Bool) : Prop :=
  (referenceCriticalStoppedTape R K x).1=referenceProcessedHorizon R K

theorem reference_critical_stopped_tv (R : Finset V) (K : ℕ)
    (q C : ℝ) (hp : 0≤q) (hq : q≤1) (hR : 0<R.card) (hQ : q^3≤1/2)
    (hC : (R.card:ℝ)*q≤C) :
    let p := bitField (E:=Finset V) q hp hq
    let τ := referenceCriticalStoppedTape R K
    let c₀ := Real.exp (-(C^3)/3)
    let e₀ := C^5/(R.card:ℝ)+C^3*((2*K+1:ℕ):ℝ)/(2*(R.card:ℝ))
    e₀≤c₀/2 →
    EventTVBound (pushMass τ (tiltedMass p (vetoWeight (erTriangleFree R))))
      (pushMass τ p.mass) (4*e₀/c₀) := by
  classical
  dsimp only
  intro hSmall
  obtain ⟨g,hg⟩ := reference_stopped_is_fixed_tape_function (referenceCriticalCappedFIFO R K)
    (referenceProcessedLateEmpty K) (referenceProcessedHorizon R K) refFIFOStart
  have h := reference_fifo_veto_sparse_tv R R.toList (2*K+1) (referenceProcessedHorizon R K)
    q C hp hq hR hQ hC g hSmall
  have hEq : (g∘fun x => (referenceCriticalCappedFIFO R K).readTrace x (referenceProcessedHorizon R K)
    refFIFOStart)=referenceCriticalStoppedTape R K := funext hg
  unfold referenceCriticalCappedFIFO at hEq
  rwa [hEq] at h

omit [Fintype V] in
theorem reference_critical_capped_miss_subset (R : Finset V) (K : ℕ) (hk : 2*K≤R.card)
    (x : Finset V→Bool) (h : referenceCriticalStopMiss R K x) : referenceLateMiss R K x := by
  intro i hi h2 hz
  obtain ⟨hm,ht,_⟩ := reference_full_fifo_late_hit_cap_match R K hk x ⟨i,hi,h2,hz⟩
  change referenceStopAt (referenceCriticalCappedFIFO R K) (referenceProcessedLateEmpty K)
    (referenceProcessedHorizon R K) x refFIFOStart=referenceProcessedHorizon R K at h
  unfold referenceCriticalCappedFIFO at h
  rw [hm] at h
  exact ht.ne h

theorem reference_critical_capped_tf_miss (R : Finset V) (K : ℕ) (hk : 2*K≤R.card)
    (q δ C : ℝ) (hp : 0<q) (hq : q<1) (hδ : 0≤δ)
    (hLow : 1/2≤q*(R.card:ℝ)) (hCal : q*(R.card:ℝ)≤1+δ) (hδK : 4*δ≤q*(K:ℝ))
    (hR : 0<R.card) (hC : (R.card:ℝ)*q≤C) (hQ : q^3≤1/2)
    (hSmall : C^5/(R.card:ℝ)≤Real.exp (-(C^3)/3)/2) :
    let p := bitField (E:=Finset V) q hp.le hq.le
    eventProb p (fun x => erTriangleFree R x∧referenceCriticalStopMiss R K x) /
      eventProb p (erTriangleFree R) ≤
      2*Real.exp (C^3/3)*(K:ℝ)*Real.exp (-((K:ℝ)^3/(64*(R.card:ℝ)^2))) := by
  dsimp only
  have H := reference_fifo_critical_tf_late_nonhit R K hk q δ C hp hq hδ
    hLow hCal hδK hR hC hQ hSmall
  apply le_trans _ H
  apply div_le_div_of_nonneg_right _ (eventProb_nonneg _ _)
  apply eventProb_mono
  intro x h
  exact ⟨h.1,reference_critical_capped_miss_subset R K hk x h.2⟩

/-- Exactly the reference continuation used by the critical comparison:
cap 2K+1, first empty at processed depth K, same globally conditioned
ER reference, splice on every positive tape for which the stop was not
forced. -/
theorem reference_critical_capped_whole_splice (R : Finset V) (K : ℕ)
    (q : ℝ) (hp : 0<q) (hq : q<1) (x : Finset V→Bool) :
    let F := referenceCriticalCappedFIFO R K
    let H := referenceProcessedHorizon R K
    let stop := referenceProcessedLateEmpty (V:=V) K
    let n := referenceStopAt F stop H x refFIFOStart
    let t := F.run x n refFIFOStart
    let T := F.readTrace x n refFIFOStart
    let U := R\t.found
    let P := (univ : Finset (Finset V))\U.powersetCard 2
    let A (y : {e // e∉P}→Bool) := erTriangleFree U (inflateRemainder P y)
    let p := bitField (E:=Finset V) q hp.le hq.le
    let p₁ := bitField (E:={e // e∉P}) q hp.le hq.le
    let Z (y : Finset V→Bool) := referenceCriticalStoppedTape R K y=referenceCriticalStoppedTape R K x
    ¬referenceCriticalStopMiss R K x → erTriangleFree (R∩t.found) x →
    ∀ B : ({e // e∈R.powersetCard 2}→Bool)→Prop,
      eventProb p (fun y => Z y∧(erTriangleFree R y∧B (refAdjacency R y))) /
        eventProb p (fun y => Z y∧erTriangleFree R y) =
      eventProb p₁ (fun y => A y∧B (refAdjacency R (referenceSplice P T y)))/eventProb p₁ A := by
  dsimp only
  intro hH hTF B
  let F := referenceCriticalCappedFIFO R K
  let H := referenceProcessedHorizon R K
  let stop : ℕ→RefFIFOState V→Prop := referenceProcessedLateEmpty K
  let n := referenceStopAt F stop H x refFIFOStart
  let Z (y : Finset V→Bool) := referenceCriticalStoppedTape R K y=referenceCriticalStoppedTape R K x
  let Z₀ (y : Finset V→Bool) := F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart
  have hEq : Z=Z₀ := funext (fun y => propext (reference_stop_fiber_iff F stop H x y refFIFOStart))
  have ht := (reference_stopAt_spec F stop H x refFIFOStart).resolve_left hH
  change K≤(F.run x n refFIFOStart).processed.card ∧ (F.run x n refFIFOStart).queue=[] ∧
    (F.run x n refFIFOStart).scan=none at ht
  change eventProb _ (fun y => Z y∧(erTriangleFree R y∧B (refAdjacency R y))) /
    eventProb _ (fun y => Z y∧erTriangleFree R y) = _
  rw [hEq]
  exact reference_fifo_whole_adjacency_splice_nonzero R R.toList (2*K+1) n q hp hq x ht.2.1 ht.2.2 hTF B

end
end JSP960.CriticalQuery.Reference
