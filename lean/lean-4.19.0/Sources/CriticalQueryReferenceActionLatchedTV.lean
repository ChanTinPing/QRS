module

public import CriticalQueryReferenceActionLatchedHellinger
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

private theorem constant_step_budget {A : Type*} [Fintype A]
    (P Q : List A→FiniteLaw A) (e : ℝ) (he : 0≤e)
    (H : ∀ h,hsq (P h) (Q h)≤e) (n : ℕ) :
    PathBudget P Q (fun h => ((n-h.length:ℕ):ℝ)*e) [] n := by
  have H' (k : ℕ) (h : List A) (hK : k+h.length=n) :
      PathBudget P Q (fun h => ((n-h.length:ℕ):ℝ)*e) h k := by
    induction k generalizing h with
    | zero => simpa only [PathBudget] using (mul_nonneg (Nat.cast_nonneg (n-h.length)) he)
    | succ k ih =>
      have h0 : n-h.length=k+1 := by omega
      refine ⟨?_,fun a=>⟨?_, ih (a::h) (by simp; omega)⟩⟩
      · dsimp only
        rw [h0,Nat.cast_succ]
        nlinarith [H h, mul_nonneg (show (0:ℝ)≤k by positivity) he]
      · simp only [List.length_cons]
        have h1 : n-(h.length+1)=k := by omega
        rw [h0,h1,Nat.cast_succ]
        linarith [H h]
  exact H' n [] (by simp)

theorem referenceAction_latched_path_tv [Fintype V]
    (R : Finset V) (g : ℕ×ℕ→Prop) (J B W K : ℕ)
    (hB : 0<B) (hBW : W≤(J+1)*B)
    (hg : ∀ s,g s→s.1≤W ∧ s.2-s.1<R.card ∧ s.2-s.1≤K)
    (q : ℝ) (hp : 0<q) (hq : q<1)
    (hBudget : (R.card:ℝ)*q*W+(K:ℝ)+W≤R.card) (n : ℕ) :
    let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
    let out := referenceActionOut R G W (referenceRankBin J B)
    EventTVBound
      (mapLaw (bitField (E:=Finset V) q hp.le hq.le) (referenceGraphReportPath out n 0)).mass
      (pathLaw (referenceLatchedIdeal R.card W J B q g) [] n).mass
      (√((n:ℝ)*referenceActionBill R.card K W q)) := by
  classical
  dsimp only
  let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
  let b := referenceRankBin (V:=V) J B
  let out := referenceActionOut R G W b
  let A := VisibleFIFOReport (Fin (J+1)) W
  let Q : List A→FiniteLaw A := referenceLatchedIdeal R.card W J B q g
  let P : List A→FiniteLaw A := fun h =>
    if ∃ z : ℕ×(Finset V→Bool), referenceGraphHistory out z.1 z.2=h then
      referenceActionChosenKernel R g J B W q hp.le hq.le h else Q h
  have hg' : ∀ z,g z→z.1≤W ∧ z.2-z.1<R.card := fun z hz=>⟨(hg z hz).1,(hg z hz).2.1⟩
  have hReach (i : ℕ) (x : Finset V→Bool) :
      P (referenceGraphHistory out i x)=
        referenceActionChosenKernel R g J B W q hp.le hq.le (referenceGraphHistory out i x) :=
    ite_eq_left ⟨(i,x),rfl⟩
  have hP := referenceAction_visible_path_law R G W q hp hq b P
    (fun i x=>(referenceAction_chosen_kernel_on_history R g J B W hB hBW hg' q hp.le hq.le i x).trans
      (hReach i x).symm) n
  rw [hP]
  let e := referenceActionBill R.card K W q
  have he : 0≤e := by dsimp [e,referenceActionBill]; positivity
  have hStep (h : List A) : hsq (P h) (Q h)≤e := by
    by_cases H : ∃ z : ℕ×(Finset V→Bool),referenceGraphHistory out z.1 z.2=h
    · obtain ⟨⟨i,x⟩,rfl⟩ := H
      rw [hReach]
      exact referenceAction_uniform_latched_hsq R g J B W K hB hBW hg q hp.le hq.le hBudget i x
    · have hEq : P h=Q h := ite_eq_right H
      rwa [hEq,hsq_self]
  simpa only [List.length_nil,Nat.sub_zero] using
    pathLaw_eventTV_of_budget P Q _ [] n (constant_step_budget P Q e he hStep n)

end
end JSP960.CriticalQuery.Reference
