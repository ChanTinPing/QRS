module

public import CriticalQueryReferenceFIFOBatchFiltration
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem referenceBatchState_tape_known (R : Finset V) (i j : ℕ) (hij : i≤j)
    (x y : Finset V→Bool) (h : referenceReadyTape R j x=referenceReadyTape R j y) :
    referenceBatchState R x i=referenceBatchState R y i := by
  have hTrace := (referenceReadyTape_fiber R j x y).mp h
  have hL := (referenceBatchTime_mono R x hij).trans (referenceReadyTime_batch R x j)
  have ht := referenceBatchTime_trace_eq R x y _ hTrace i hL
  unfold referenceBatchState
  rw [←ht]
  exact (referenceFullFIFO R).trace_agreement_prefix x y _ refFIFOStart hTrace _ hL

def referencePhysicalCentered (R : Finset V) (q : ℝ) (i : ℕ) (x : Finset V→Bool) : ℝ :=
  if i<R.card then (referencePhysicalBirths R x i:ℝ)-referencePhysicalBirthMean R x q i else 0

omit [Fintype V] in
theorem referencePhysicalCentered_observed (R : Finset V) (q : ℝ) (i : ℕ)
    (x y : Finset V→Bool) (h : referenceReadyTape R (i+1) x=referenceReadyTape R (i+1) y) :
    referencePhysicalCentered R q i x=referencePhysicalCentered R q i y := by
  by_cases hi : i<R.card
  · have hP := referenceReadyTape_refines R i (i+1) (Nat.le_succ i) x y h
    have hR := referenceReadyState_tape_known R i x y hP
    have hB₀ := referenceBatchState_tape_known R i (i+1) (Nat.le_succ i) x y h
    have hB₁ := referenceBatchState_tape_known R (i+1) (i+1) le_rfl x y h
    have hx := referenceQueueCount_step R x i hi
    have hy := referenceQueueCount_step R y i hi
    unfold referenceQueueCount at hx hy
    rw [hB₀,hB₁] at hx
    simp only [referencePhysicalCentered,hi,if_true,referencePhysicalBirthMean,hR]
    linarith
  · simp [referencePhysicalCentered,hi]

omit [Fintype V] in
theorem referenceBirthCount_as_filter (v : V) (S : Finset V) (x : Finset V→Bool) :
    referenceBirthCount (fun u : ↥S => x {v,u.val}) =
      ((S.filter (fun u => x {v,u}=true)).card:ℝ) := by
  unfold referenceBirthCount
  change (∑ u : ↥S,(if x {v,u.val} then (1:ℝ) else 0))=_
  rw [show (∑ u : ↥S,(if x {v,u.val} then (1:ℝ) else 0)) =
      ∑ u∈S, (if x {v,u} then (1:ℝ) else 0) from
    sum_coe_sort S (fun u => if x {v,u} then (1:ℝ) else 0)]
  rw [←sum_filter]
  simp

theorem reference_fifo_physical_row_mgf (R : Finset V) (i : ℕ) (hi : i<R.card)
    (q : ℝ) (hp : 0<q) (hq : q<1) (θ : ℝ) (ht : |θ|≤1) (z : ℕ×List (Finset V×Bool)) :
    let p := bitField (E:=Finset V) q hp.le hq.le
    let H := referenceReadyTape R
    (∑ x∈univ.filter (fun x => H i x=z),p.mass x*Real.exp (θ*referencePhysicalCentered R q i x)) ≤
      Real.exp (θ^2*q*(R.card:ℝ))*∑ x∈univ.filter (fun x => H i x=z),p.mass x := by
  classical
  dsimp only
  by_cases hz : ∃ x,referenceReadyTape R i x=z
  · obtain ⟨x,hx⟩ := hz
    subst z
    let t := referenceReadyState R x i
    obtain ⟨hc,_,_,v,Q,hQ⟩ := referenceReadyState_clean R x i hi
    let S := R\t.found
    have hvD : v∈t.found := by change v∈(referenceReadyState R x i).found; rw [hc.all,hQ]; simp
    have hv : v∉S := fun h => (mem_sdiff.mp h).2 hvD
    have hvP : v∉t.processed := by
      intro h
      exact disjoint_left.mp hc.disjoint h (by rw [hQ]; simp)
    have hSP : Disjoint S t.processed := disjoint_left.mpr
      (fun u ha hb => (mem_sdiff.mp ha).2 (hc.procSub hb))
    let H (y : Finset V→Bool) := referenceReadyTape R i y=referenceReadyTape R i x
    let Z (y : Finset V→Bool) := (referenceFullFIFO R).readTrace y (referenceReadyTime R x i) refFIFOStart=
      (referenceFullFIFO R).readTrace x (referenceReadyTime R x i) refFIFOStart
    let p := bitField (E:=Finset V) q hp.le hq.le
    let w (y : Finset V→Bool) := Real.exp (θ*(referenceBirthCount (fun u : ↥S => y {v,u.val})-q*(S.card:ℝ)))
    have hHZ : (univ : Finset (Finset V→Bool)).filter H=univ.filter Z := by
      ext y
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun h => ((referenceReadyTape_fiber R i x y).mp h.symm).symm,
        fun h => ((referenceReadyTape_fiber R i x y).mpr h.symm).symm⟩
    have hval (y : Finset V→Bool) (hy : y∈univ.filter H) :
        Real.exp (θ*referencePhysicalCentered R q i y)=w y := by
      have hT := referenceReadyState_tape_known R i y x (mem_filter.mp hy).2
      have hF : (referenceReadyState R y i).found=t.found := congrArg RefFIFOState.found hT
      have hYQ : (referenceReadyState R y i).queue=v::Q := by rw [hT,hQ]
      simp [referencePhysicalCentered,hi,referencePhysicalBirthMean,referencePhysicalBirths,hYQ,hF,
        w,referenceBirthCount_as_filter,S]
    have hh := reference_fifo_next_birth_fiber_mgf R R.toList (R.card+1) (referenceReadyTime R x i)
       q hp hq x v S hv θ ht hc.scan hvP hSP
    dsimp only at hh
    change (∑ y∈univ.filter Z,p.mass y*w y) ≤ Real.exp (θ^2*q*(S.card:ℝ))*eventProb p Z at hh
    have hpZ : eventProb p Z=(∑ y∈univ.filter Z,p.mass y) := by
      rw [eventProb,sum_filter]
      exact sum_congr rfl (fun y _ => by by_cases hZ : Z y <;> simp [hZ,Z])
    rw [hpZ] at hh
    change (∑ y∈univ.filter H,p.mass y*Real.exp (θ*referencePhysicalCentered R q i y))≤
      Real.exp (θ^2*q*(R.card:ℝ))*∑ y∈univ.filter H,p.mass y
    rw [sum_congr rfl (fun y hy => congrArg (p.mass y * ·) (hval y hy)),hHZ]
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun y _ => p.nonneg y))
    rw [Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤θ^2*q)
    exact_mod_cast card_le_card (show S⊆R from sdiff_subset)
  · have hEmpty : (univ : Finset (Finset V→Bool)).filter (fun x => referenceReadyTape R i x=z)=∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      exact fun x hx => hz ⟨x,(mem_filter.mp hx).2⟩
    rw [hEmpty,sum_empty,sum_empty,mul_zero]

/-- Centrally calibrated ER has an actual empty-queue boundary before
2K processed vertices, except for the displayed explicit finite error.
The graph is independent-edge ER here; the full TF reference inherits
bounds by separate lower control of the normalizing veto probability. -/
theorem reference_fifo_late_nonhit_actual
    (R : Finset V) (K : ℕ) (hk : 2*K≤R.card)
    (q δ θ : ℝ) (hp : 0<q) (hq : q<1) (hδ : 0≤δ) (hCal : q*(R.card:ℝ)≤1+δ)
    (hθ : 0≤θ) (ht : θ≤1) :
    eventProb (bitField (E:=Finset V) q hp.le hq.le)
      (fun x => ∀ i,K ≤ i → i ≤ 2*K → referenceQueueCount R x i≠0) ≤
      (K:ℝ)*Real.exp (2*(K:ℝ)*θ^2*q*(R.card:ℝ)-θ*(q*(K:ℝ)^2-2*(K:ℝ)*δ)) := by
  classical
  let p := bitField (E:=Finset V) q hp.le hq.le
  apply reference_late_no_empty_probability p (referenceQueueCount R) (referencePhysicalBirths R)
    (fun x i => referencePhysicalBirthMean R x q i) K q δ θ (2*(K:ℝ)*θ^2*q*(R.card:ℝ)) hp.le hδ hθ
  · intro; rfl
  · intro x i hi
    exact referenceQueueCount_step R x i (hi.trans_le hk)
  · intro x i hi
    exact (referencePhysicalBirthMean_upper R x q hp.le i (hi.trans_le hk)).trans (sub_le_sub_right hCal _)
  · intro j hj
    have hjk : j≤2*K := by omega
    have hθ' : |θ|≤1 := by rw [abs_of_nonneg hθ]; exact ht
    have H := reference_refining_interval_mgf p (referenceReadyTape R) (referencePhysicalCentered R q) j (2*K)
      hjk θ (θ^2*q*(R.card:ℝ)) (referenceReadyTape_refines R) (referencePhysicalCentered_observed R q)
      (fun i hi => reference_fifo_physical_row_mgf R i (hi.trans_le hk) q hp hq θ hθ')
    have hObs (x : Finset V→Bool) :
        (∑ i∈Ico j (2*K),referencePhysicalCentered R q i x) =
          ∑ i∈Ico j (2*K),((referencePhysicalBirths R x i:ℝ)-referencePhysicalBirthMean R x q i) := by
      apply sum_congr rfl
      intro i hi
      simp [referencePhysicalCentered,(mem_Ico.mp hi).2.trans_le hk]
    simp_rw [hObs] at H
    apply H.trans
    rw [Real.exp_le_exp]
    have hC : ((2*K-j:ℕ):ℝ)≤2*(K:ℝ) := by exact_mod_cast Nat.sub_le (2*K) j
    nlinarith [mul_le_mul_of_nonneg_left hC (show 0≤θ^2*q*(R.card:ℝ) by positivity)]

end
end JSP960.CriticalQuery.Reference
