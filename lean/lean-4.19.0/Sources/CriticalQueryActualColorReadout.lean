module

public import CriticalQueryRealMarkedPoisson
@[expose] public section

/-!
# Read actual marked offspring directly from the uniform retained set
There is no observer-side resampling step in the exact colored transcript.
The finite Poisson overflow atom is unreachable for the real batch if its
cutoff exceeds the total number of queried sites.
-/
namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable FixedSample
noncomputable section

def decodeWindow {N : ℕ} (u : Option (Fin N)) : ℕ :=
  match u with
  | none => N
  | some z => z.val

theorem decode_addWindow {N : ℕ} (x y : Option (Fin N)) :
    decodeWindow (addWindow (x,y)) = min N (decodeWindow x + decodeWindow y) := by
  cases x with
  | none => cases y <;> simp [addWindow,decodeWindow]
  | some a =>
    cases y with
    | none => simp [addWindow,decodeWindow]
    | some b =>
      by_cases h : a.val+b.val<N
      · simp [addWindow,decodeWindow,h,Nat.min_eq_right h.le]
      · simp [addWindow,decodeWindow,h,Nat.min_eq_left (Nat.le_of_not_gt h)]

theorem decode_countFold (W m : ℕ) (u : Path (Option (Fin (W+2))) m) :
    decodeWindow (countFold W m u) =
      min (W+2) (∑ i, decodeWindow (pathEquiv _ m u i)) := by
  induction m with
  | zero => simp [countFold,decodeWindow]
  | succ m ih =>
    change decodeWindow (addWindow (u.1,countFold W m u.2)) = _
    rw [decode_addWindow,ih,Fin.sum_univ_succ]
    change min (W+2) (decodeWindow u.1+min (W+2) (∑ i, decodeWindow (pathEquiv _ m u.2 i))) =
      min (W+2) (decodeWindow u.1+(∑ i, decodeWindow (pathEquiv _ m u.2 i)))
    omega

theorem pathEquiv_mapPath {A B : Type*} (f : A→B) (m : ℕ) (w : Path A m) (i : Fin m) :
    pathEquiv B m (mapPath f m w) i = f (pathEquiv A m w i) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih w.2 j

theorem pathEquiv_readBits {V : Type*} [DecidableEq V] (xs : List V) (S : Finset V)
    (hn : xs.Nodup) (i : Fin xs.length) :
    pathEquiv Bool xs.length (readBits xs S) i = decide (xs.get i∈S) := by
  induction xs generalizing S with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change pathEquiv Bool xs.length (readBits xs (S.erase x)) j =
        decide (xs.get j∈S)
      rw [ih _ (List.nodup_cons.mp hn).2 j]
      have hne : xs.get j≠x := fun h => (List.nodup_cons.mp hn).1 (h ▸ xs.get_mem j)
      by_cases hs : xs.get j∈S
      · have hs' : xs.get j∈S.erase x := mem_erase.mpr ⟨hne,hs⟩
        simp only [hs,hs',decide_true]
      · have hs' : xs.get j∉S.erase x := fun hh => hs (mem_erase.mp hh).2
        simp only [hs,hs',decide_false]

theorem bucket_decode_true {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (xs : List V) (S : Finset V) (W : ℕ) (hn : xs.Nodup) (hW : xs.length<W+2)
    (c : Fin xs.length→I) (b : I) :
    decodeWindow (markedEval c W (readBits xs S) b) =
      ∑ j : {j : Fin xs.length // c j=b}, if xs.get j.1∈S then 1 else 0 := by
  let z : Path (Option (Fin (W+2))) xs.length := mapPath (bitToWindow W) _ (readBits xs S)
  change decodeWindow (countFold W (bucketSize c b) ((reshape _ (colorBuckets c) z) b)) = _
  refine (decode_countFold W _ _).trans ?_
  let f : {j : Fin xs.length // c j=b} ≃ Fin (bucketSize c b) := Fintype.equivFin _
  have ht (j : Fin (bucketSize c b)) :
      decodeWindow (pathEquiv _ (bucketSize c b) ((reshape _ (colorBuckets c) z) b) j) =
        if xs.get (f.symm j).1∈S then 1 else 0 := by
    let j' := (f.symm j).1
    change decodeWindow (pathEquiv _ (bucketSize c b)
      ((pathEquiv _ (bucketSize c b)).symm (fun k =>
        pathEquiv _ xs.length z ((colorBuckets c).symm ⟨b,k⟩))) j) = _
    rw [Equiv.apply_symm_apply]
    have hj : (colorBuckets c).symm ⟨b,j⟩ = j' := rfl
    rw [hj,pathEquiv_mapPath,pathEquiv_readBits _ _ hn]
    change decodeWindow (bitToWindow W (decide (xs.get j'∈S))) =
      (if xs.get j'∈S then 1 else 0)
    by_cases hs : xs.get j'∈S <;> simp only [hs,ite_true,ite_false,decide_true,decide_false,
      bitToWindow,Bool.false_eq_true,decodeWindow,Fin.val_one,Fin.val_zero]
  simp_rw [ht]
  have hf : (∑ j : Fin (bucketSize c b), if xs.get (f.symm j).1∈S then 1 else 0) =
      ∑ j : {j : Fin xs.length // c j=b}, if xs.get j.1∈S then 1 else 0 := by
    apply Fintype.sum_equiv f.symm
    intros
    rfl
  rw [hf]
  have hle : (∑ j : {j : Fin xs.length // c j=b}, if xs.get j.1∈S then 1 else 0) ≤ xs.length := by
    have h1 := sum_le_sum (s := (univ : Finset {j : Fin xs.length // c j=b}))
      (fun j _ => show (if xs.get j.1∈S then 1 else 0) ≤ (1:ℕ) by split <;> omega)
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at h1
    have hc := Fintype.card_subtype_le (fun j : Fin xs.length => c j=b)
    rw [Fintype.card_fin] at hc
    exact h1.trans hc
  exact Nat.min_eq_right (hle.trans hW.le)

/-- True output atom identity against the actual full fine history.
Thus the prior Hellinger theorem applies to observable FIFO counts, not
just to an auxiliary coupling's output. -/
theorem mapped_bits_after_actual_history {V A : Type*} [DecidableEq V] [Fintype A] [DecidableEq A]
    (U : Finset V) (k : ℕ) (ys : List (Observation V))
    (hy : feasible U k ys) (hp : sliceMean U k (eagerWeight (fun _ => 1) ys) ≠ 0)
    (xs : List V) (f : Path Bool xs.length→A) (a : A) :
    let U' := (traceCursor U k ys).1
    let k' := (traceCursor U k ys).2
    (mapLaw (bitsLaw U' k' xs (traceCursor_quota U k ys hy)) f).mass a =
      sliceMean U k (eagerWeight (fun S => if f (readBits xs S)=a then 1 else 0) ys) /
        sliceMean U k (eagerWeight (fun _ => 1) ys) := by
  dsimp only
  rw [eager_posterior _ U k ys hy hp]
  let U' := (traceCursor U k ys).1
  let k' := (traceCursor U k ys).2
  classical
  simp only [mapLaw,pushMass,bitsLaw,bitsMass]

  apply Eq.trans (b := ∑ w : Path Bool xs.length, sliceMean U' k'
    (fun S => if readBits xs S=w ∧ f w=a then 1 else 0))
  · apply sum_congr rfl
    intro w _
    by_cases h : f w=a
    · simp only [h,ite_true,and_true]
      apply congrArg (sliceMean U' k')
      funext S
      by_cases ht : readBits xs S=w <;> simp only [ht,ite_true,ite_false]
    · simp [h,sliceMean]
  · rw [← sliceMean_sum]
    apply congrArg (sliceMean U' k')
    funext S
    by_cases h : f (readBits xs S)=a
    · rw [ite_eq_left h, sum_eq_single (readBits xs S)]
      · simp [h]
      · intro b _ hb
        exact ite_eq_right (fun hb' => hb hb'.1.symm)
      · simp
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro b _
      have hn : ¬ (readBits xs S=b ∧ f b=a) := by
        rintro ⟨he,hb⟩
        exact h (he.symm ▸ hb)
      simp only [hn,ite_false]

#print axioms bucket_decode_true
#print axioms mapped_bits_after_actual_history
end
end JSP960.CriticalQuery.Poissonization
