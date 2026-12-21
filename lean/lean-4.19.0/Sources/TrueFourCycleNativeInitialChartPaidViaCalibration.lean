module

public import TrueFourCycleNativeInitialUniqueDecodedPivot
@[expose] public section

/-! Initial effective chart on a real trimmed cut host, priced
from the calibrated physical catalogue only. The hypotheses
are genuine row/caller facts supplied by the actual brace
admissions; there is no independently postulated fixed-chart
probability or calibration on a proxy graph. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
variable {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer)

set_option maxHeartbeats 7200000 in
theorem actual_initial_chart_bound_from_calibrated_physical_rows
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (tag : J×Bool↪HostEdge g) (e : HostEdge g)
    (a : K→Address Unit g (trimOffers os ban) B)
    (hA : ∀ k,a k∈catalog (a k).1 ∧ supportedFocus (a k).1)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (hPos : ∀ k,0<(callStem (nextCall (a k))).length)
    (hPref : ∀ k,callStem (nextCall (a k))<+:ter e)
    (hSep : Function.Injective (fun k=>(callStem (nextCall (a k))).length))
    (q : ℕ) (hQ : q≤B) (hK : ∀ k,(nextCall (a k)).history.back.length+q≤B)
    (pin : (J⊕K)↪EffectiveScopedBase g os B ban)
    (hPin : ∀ p f z,pin p=.inr (f,z) → addressGateWord z<+:ter f)
    (rPin : J⊕K→Bool) (rSide : ((J×Bool)⊕K)→Address (HostEdge g) g (trimOffers os ban) B→Bool)
    (col : J⊕K→Bool⊕Unit) (rk : J⊕K→ℕ)
    (D : ℝ) (hD : 1024≤D)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark D s)
    (hS : ∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark D s) :
    let cl := initialFreshRows ban tag e a
    let mark (x : ScopeKeys g os B ban Bool→ℝ) (j : J⊕K) := x (pin j,rPin j)
    let bank (x : ScopeKeys g os B ban Bool→ℝ) (j : (J×Bool)⊕K)
      (w : Address (HostEdge g) g (trimOffers os ban) B) :=
      x (taggedAttachmentScopeEmbedding ban (w,rSide j w))
    let src : (J×Bool)⊕K→J⊕K := Sum.elim (fun z=>.inl z.1) Sum.inr
    let m := Fintype.card (J⊕K)
    PriorityClockLaw.clockMeasure clockMeasure
      {x : ScopeKeys g os B ban Bool→ℝ |
        Function.Injective (mark x) ∧ (∀ j,mark x j∈Icc (0:ℝ) 1) ∧
        (∀ i j,col i=col j → mark x i<mark x j → rk i<rk j) ∧
        ∀ j,privateRowPass (retainedSideCatalog {ter (cl j).root} (cl j)) q (mark x (src j)) (bank x j)}≤
      (ENNReal.ofReal (48*paidWindowMass D 1))^m*(m.factorial:ℝ≥0∞)⁻¹ := by
  classical
  intro cl mark bank src m
  let J' := {j : J // j∈(Finset.univ : Finset J)}
  let K' := {j : K // j∈(Finset.univ : Finset K)}
  let v : (J'×Bool)⊕K'→(J×Bool)⊕K := Sum.elim (fun z=>.inl (z.1.val,z.2)) (fun z=>.inr z.val)
  have hBij : Function.Surjective v := by
    intro j
    cases j with
    | inl j => exact ⟨.inl (⟨j.1,Finset.mem_univ _⟩,j.2),rfl⟩
    | inr j => exact ⟨.inr ⟨j,Finset.mem_univ _⟩,rfl⟩
  have hInj : Function.Injective v := by
    intro j k h
    cases j with
    | inl j =>
      cases k with
      | inl k =>
        have hEq : (j.1.val,j.2)=(k.1.val,k.2) := Sum.inl.inj h
        exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst hEq)) (congrArg (fun z : J×Bool=>z.2) hEq))
      | inr k => cases h
    | inr j =>
      cases k with
      | inl k => cases h
      | inr k => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  have hCap (j : (J'×Bool)⊕K') : (cl (v j)).history.back.length+q≤B := by
    cases j with
    | inl j => simpa [cl,initialFreshRows,rootCall,History.empty,v] using hQ
    | inr j => exact hK j.val
  have hSp (j : (J'×Bool)⊕K') : callStem (cl (v j))<+:ter (cl (v j)).root := by
    obtain ⟨_,rfl,h⟩ := initial_fresh_rows_have_terminal_prefixes ban tag e a ter hPref (v j)
    exact h
  have hOne (i j : (J'×Bool)⊕K') (ht : (cl (v i)).root=(cl (v j)).root)
      (hs : callStem (cl (v i))=callStem (cl (v j))) : i=j :=
    hInj (initial_fresh_rows_distinct_stems ban tag tag.injective e a hPos hSep _ _ ht hs)
  have hNamed (j : J') (b : Bool) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      let c := cl (v (.inl (j,b)))
      firstRowPassMass c (retainedSideCatalog {ter c.root} c) q s≤ENNReal.ofReal (4*benchmark D s) := by
    let z := tag (j.val,b)
    let c : Call (HostEdge g) g (trimOffers os ban) B := rootCall z {z}
    have hCS : supportedFocus c := by change ({z}:Finset (HostEdge g)).card≤1; simp
    exact actual_initial_named_retained_row_bound hw c hCS q (hCap (.inl (j,b))) (ter z) s D hD hs
      (hS z s hs) (hC q (by simp))
  have hPrivate (j : K') (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      let c := cl (v (.inr j))
      firstRowPassMass c (retainedSideCatalog {ter c.root} c) q s≤8*weightENN D s := by
    let z := attachAddressTag e (a j.val)
    have hAZ : z∈catalog z.1 := by
      have h := (hA j.val).1
      change z∈catalog (attachCallTag e (a j.val).1)
      rw [attach_tag_catalog]
      exact List.mem_map.mpr ⟨a j.val,h,rfl⟩
    have hCZ : supportedFocus z.1 := (hA j.val).2
    exact actual_initial_private_retained_row_bound hw z hAZ hCZ q (hCap (.inr j)) (ter e) s D hD hs hC
  have hP := actual_initial_paid_chart_all_ranked_chambers ban (m:=m) rfl col rk
    (cl∘v) ter q hCap hSp hOne pin hPin rPin (fun j=>rSide (v j)) D (by linarith) hNamed hPrivate
  have hB : (Fintype.card (Bool⊕Unit):ℝ≥0∞)=3 := by simp [Fintype.card_sum]
  change _≤_
  refine ((measure_mono ?_).trans hP).trans_eq ?_
  · intro x hx
    change Function.Injective (mark x) ∧ (∀ j,mark x j∈Icc (0:ℝ) 1) ∧
      (∀ i j,col i=col j → mark x i<mark x j → rk i<rk j) ∧
      ∀ j,privateRowPass (retainedSideCatalog {ter (cl j).root} (cl j)) q (mark x (src j)) (bank x j) at hx
    exact ⟨hx.1,hx.2.1,hx.2.2.1,fun j=>by
      cases j with
      | inl j => exact hx.2.2.2 (v (.inl j))
      | inr j => exact hx.2.2.2 (v (.inr j))⟩
  · rw [hB,←mul_assoc (((3:ℝ≥0∞)^m)*((16:ℝ≥0∞)^m)),←mul_pow,←mul_pow]
    rw [show (3:ℝ≥0∞)*16=ENNReal.ofReal (48:ℝ) by norm_num,
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤48)]

end
end JSP960.TrueFourCycle

