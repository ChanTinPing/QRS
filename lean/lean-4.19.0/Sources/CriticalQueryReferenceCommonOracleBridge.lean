module

public import CriticalQueryReferenceActionPath
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

omit [Fintype V] in
theorem referenceAction_visible_counts_on_prefix
    (R : Finset V) (g : RefFIFOState V→Prop) (W n : ℕ)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J) (x : Finset V→Bool)
    (hRun : ∀ i<n,g (referenceActionState R g x i) ∧ (referenceActionState R g x i).processed.card<R.card)
    (hClip : ∀ i<n,∀ v L,(referenceActionState R g x i).queue=v::L →
      ((R\(referenceActionState R g x i).found).filter (fun u=>x {v,u}=true)).card≤W+2) :
    visibleFIFOState (referenceGraphHistory (referenceActionOut R g W bin) n x)=
      referenceActionCoordinates (referenceActionState R g x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hOld := ih (fun i hi => hRun i (by omega)) (fun i hi => hClip i (by omega))
    have hN := hRun n (by omega)
    let s := referenceActionState R g x n
    rw [referenceGraphHistory]
    cases hQ : s.queue with
    | nil =>
      have hO : referenceActionOut R g W bin n x=none := by
        change referenceActionKnownOut R g W bin s x=_
        change g s ∧ s.processed.card<R.card at hN
        simp [referenceActionKnownOut,hN,hQ]
      rw [hO,visibleFIFOState,hOld]
      exact (referenceAction_root_coordinates R g x n hN hQ).symm
    | cons v L =>
      obtain ⟨a,hA,hB⟩ := referenceActionOut_exact_birth_count R g W bin x n hN v L hQ
        (hClip n (by omega) v L hQ)
      rw [hA,visibleFIFOState,hOld,hB]
      exact (referenceAction_pop_coordinates R g x n hN v L hQ).symm

omit [Fintype V] in
/-- Local reference Hellinger bound against the shared visible Poisson
oracle, after decoding the physical queue and the exact remaining quota.
Restart costs zero and pop pays the explicit reference ledger. -/
theorem referenceAction_common_oracle_hsq
    (R : Finset V) (g : RefFIFOState V→Prop) (W i : ℕ)
    (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J) (slots : ℕ→J→ℕ)
    (x : Finset V→Bool) (h : List (VisibleFIFOReport J W))
    (hActive : g (referenceActionState R g x i) ∧ (referenceActionState R g x i).processed.card<R.card)
    (hDecode : visibleFIFOState h=referenceActionCoordinates (referenceActionState R g x i))
    (hSlot : ∀ j,referenceSlotSize (bin (referenceActionState R g x i)) j=
        (slots ((referenceActionState R g x i).queue.length-1) j:ℝ))
    (hGate : let s := referenceActionState R g x i
      (∑ j, (R.card:ℝ)*q^2*(slots (s.queue.length-1) j:ℝ))≤((R.card-s.found.card:ℕ):ℝ)*q) :
    let s := referenceActionState R g x i
    let m := (R\s.found).card
    let L := s.queue.tail.toFinset.card
    hsq (referenceActionFineKernel R g W q hp hq bin s) (visibleFIFOPoisson R.card W q slots h) ≤
      2*(m:ℝ)*q^2+4*(((R.card:ℝ)-(m:ℝ))*q^2*(L:ℝ)+(m:ℝ)*q^3*(L:ℝ)^2) := by
  classical
  dsimp only at hGate ⊢
  let s := referenceActionState R g x i
  let m := (R\s.found).card
  let L := s.queue.tail.toFinset.card
  have hm : m≤R.card := card_le_card sdiff_subset
  have hSz : m=R.card-s.found.card := card_sdiff_of_subset (referenceActionState_clean R g x i).found
  change hsq (referenceActionFineKernel R g W q hp hq bin s) _ ≤
    2*(m:ℝ)*q^2+4*(((R.card:ℝ)-(m:ℝ))*q^2*(L:ℝ)+(m:ℝ)*q^3*(L:ℝ)^2)
  change g s ∧ s.processed.card<R.card at hActive
  let oracleAt (d : ℕ×ℕ) : FiniteLaw (VisibleFIFOReport J W) :=
    if d.1=0 then mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _ => none) else
      mapLaw (poiColors (visibleUpRates R.card q slots d.1 d.2)
        (visibleUpRates_nonneg R.card q slots d.1 d.2) W) some
  change hsq _ (oracleAt (visibleFIFOState h)) ≤ _
  rw [hDecode]
  change hsq _ (oracleAt (referenceActionCoordinates s)) ≤ _
  unfold oracleAt referenceActionCoordinates
  dsimp only
  cases hQ : s.queue with
  | nil =>
    have hk : referenceActionFineKernel R g W q hp hq bin s=referenceNoneAction W := by
      simp [referenceActionFineKernel,hActive,hQ]
    rw [hk]
    simp only [List.length_nil,ite_true]
    change hsq (referenceNoneAction W) (referenceNoneAction W) ≤ _
    rw [hsq_self]
    exact add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) (sq_nonneg q)) (Nat.cast_nonneg _))
        (by positivity)))
  | cons v Q =>
    simp only [List.length_cons,Nat.add_one_ne_zero,ite_false]
    let b := visibleUpRates R.card q slots (v::Q).length s.found.card
    let hb := visibleUpRates_nonneg R.card q slots (v::Q).length s.found.card
    have hk : referenceActionFineKernel R g W q hp hq bin s=
        mapLaw (referenceVisibleReportLaw (bin s) q hp hq W m) some := by
      simp [referenceActionFineKernel,hActive,hQ,m]
    rw [hk]
    change hsq (mapLaw (referenceVisibleReportLaw (bin s) q hp hq W m) some)
      (mapLaw (poiColors b hb W) some) ≤ _
    have hMark (j : J) : b (some j)=(R.card:ℝ)*q^2*referenceSlotSize (bin s) j := by
      unfold b visibleUpRates
      have H := hSlot j
      change referenceSlotSize (bin s) j=(slots (s.queue.length-1) j:ℝ) at H
      rw [H,hQ]
    have hTot : (∑ j,b j)=(m:ℝ)*q := by
      rw [hSz]
      apply visibleUpRates_exact_total
      change (∑ j, (R.card:ℝ)*q^2*(slots (s.queue.length-1) j:ℝ))≤((R.card-s.found.card:ℕ):ℝ)*q at hGate
      simpa only [hQ] using hGate
    have H := reference_visible_report_to_common_ideal (bin s) q hp hq R.card W m
      (by exact_mod_cast hm) b hb hMark hTot
    have hCast : Fintype.card ↥(s.queue.tail.toFinset)=L := Fintype.card_coe _
    rw [hCast] at H
    exact (hsq_mapLaw _ _ _).trans H

end
end JSP960.CriticalQuery.Reference
