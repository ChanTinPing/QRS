module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeFreshCavity
@[expose] public section

/-! Quantitative mixed fixed-cell likelihood. The old portion
is the checked stopped-record law; the explicitly calibrated
new named and private rows supply their own pointwise product.
Only one full ordering of all paid clocks is charged here.
A bounded-alphabet interleaving sum is a separate step. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline
open Set MeasureTheory
open scoped ENNReal List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {J K O Ans : Type*} [Fintype J] [Fintype K]
variable [Fintype O] [DecidableEq O] [Countable Ans]
variable {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer)
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
local notation "Addr" => Address (HostEdge g) g (trimOffers os ban) B
local instance (w : List Addr) : Fintype {a // a∈w} :=
  Fintype.ofFinset (p := {a | a ∈ w}) w.toFinset (fun _=>List.mem_toFinset)
local instance (a : Addr) : DecidablePred (fun q=>q∈Cone a) := Classical.decPred _

set_option maxHeartbeats 6800000 in
theorem actual_stopped_mixed_named_private_paid_cell_bound_at_tags
    {m : ℕ} (old : Finset (Fin m))
    (slot : (J⊕K)≃{j : Fin m // j∉old})
    (G : Program O ℝ Ans) (hG : MeasurableFibers (G.run : (O→ℝ)→List O×Ans))
    (read : Finset O) (accept : List O×Ans→Prop)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (tag : J×Bool→HostEdge g) (e : HostEdge g)
    (a : K→Address Unit g (trimOffers os ban) B)
    (hA : ∀ k,a k∈catalog (a k).1 ∧ supportedFocus (a k).1)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (q : ℕ) (hQ : q≤B) (hK : ∀ k,(nextCall (a k)).history.back.length+q≤B)
    (D : ℝ) (hD : 1024≤D) (β₀ : ℝ≥0∞)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark D s)
    (hS : ∀ (j : J) (b : Bool) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) (tag (j,b)) {tag (j,b)})
        (q+1) s).toReal≤2*benchmark D s) :
    let c := initialFreshRows ban tag e a
    let row := fun j=>retainedSideCatalog {ter (c j).root} (c j)
    let I := Σ j : ((J×Bool)⊕K),{z // z∈row j}
    let addr (i : I) := i.2.val
    let src : ((J×Bool)⊕K)→J⊕K := Sum.elim (fun z=>.inl z.1) Sum.inr
    let L := {o : O // o∈read}→ℝ
    let N := {o : O // o∉read}→ℝ
    let P₀ := {j : Fin m // j∈old}
    let P₁ := {j : Fin m // j∉old}
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : O=>ℝ) (fun o=>o∈read)
    let R := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m=>ℝ) (fun j=>j∈old)
    let θ := (Measure.pi (fun _ : {o : O // o∈read}=>clockMeasure)).restrict
      (stoppedScopeLocal G read accept)
    let box := {x : P₀→ℝ | ∀ j,x j∈Icc (0:ℝ) 1}
    let w (u : P₀→ℝ) := β₀*∏ j,weightENN D (u j)
    ∀ (key : P₁⊕(Σ i : I,{z // z∈Cone (addr i)})↪{o : O // o∉read})
      (oldPin : L→(P₀→ℝ)),Measurable oldPin →
    Measure.map oldPin θ≤(Measure.pi (fun _ : P₀=>clockMeasure)).withDensity
      (fun u=>if u∈box then w u else ⊤) →
    let pin (z : L×N) (p : P₁) := z.2 (key (.inl p))
    let E := {z : L×N | (StrictMono (R.symm (oldPin z.1,pin z)) ∧
      (∀ j,R.symm (oldPin z.1,pin z) j∈Icc (0:ℝ) 1)) ∧
      ∀ i : I,(fun u : {z // z∈Cone (addr i)}=>z.2 (key (.inr ⟨i,u⟩)))∈
        freshCandidateConeMass (addr i) q (pin z (slot (src i.1)))}
    Measure.map split ((PriorityClockLaw.clockMeasure clockMeasure).restrict
      (stoppedScopeCell G read accept)) E ≤
      (β₀*(16:ℝ≥0∞)^Fintype.card (J⊕K)) *
        ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro c row I addr src L N P₀ P₁ split R θ box w key oldPin hOld hOldBound pin E
  let new := Finset.univ\old
  have hDis : Disjoint old new :=
    Finset.disjoint_left.mpr (fun i hi hn=>(Finset.mem_sdiff.mp hn).2 hi)
  have hUnion : old∪new=Finset.univ := by ext i; simp [new]
  have hRoom (i : (J×Bool)⊕K) : (c i).history.back.length+q≤B := by
    cases i with
    | inl j => simpa [c,initialFreshRows,rootCall,History.empty] using hQ
    | inr j => exact hK j
  have hCap (i : I) : (addr i).1.history.back.length+q≤B := by
    have h := (catalog_mem.mp (retainedSideCatalog_subset _ _ i.2.property)).1
    change i.2.val.1.history.back.length+q≤B
    rw [h]
    exact hRoom i.1
  let β₁ := (16:ℝ≥0∞)^Fintype.card (J⊕K)
  let hor (u : L×(P₁→ℝ)) (i : I) := u.2 (slot (src i.1))
  have hHor (i : I) : Measurable (fun t=>hor t i) :=
    (measurable_pi_apply _).comp measurable_snd
  have hW : Measurable w := measurable_const.mul
    (Finset.measurable_prod _ (fun j _=>(weightENN_measurable D).comp (measurable_pi_apply j)))
  have hProd (y : L) (t : P₁→ℝ)
      (h : StrictMono (R.symm (oldPin y,t)) ∧ ∀ j,R.symm (oldPin y,t) j∈Icc (0:ℝ) 1) :
      (∏ i : I,failMass (addr i) q (hor (y,t) i))≤
        1*(β₁*∏ j : P₁,if j.val∈new then weightENN D (t j) else 1) := by
    have hUnit (j : P₁) : t j∈Icc (0:ℝ) 1 := by
      have hJ := h.2 j.val
      change (if hj : j.val∈old then oldPin y ⟨j.val,hj⟩ else t ⟨j.val,hj⟩)∈Icc (0:ℝ) 1 at hJ
      simpa only [dite_eq_right j.property] using hJ
    have hX := mixed_actual_new_named_and_private_gate_mass_product_at_tags ban hw tag e a hA ter q hQ hK
      D hD hC hS (t∘slot) (fun j=>hUnit (slot j))
    have hLeft : (∏ i : I,failMass (addr i) q (hor (y,t) i))=
        ∏ j,∏ a∈(row j).toFinset,failMass a q (t (slot (src j))) := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro j _
      change (∏ z : {u // u∈row j},failMass z.val q (t (slot (src j))))=_
      exact (Finset.prod_subtype (row j).toFinset (fun _=>List.mem_toFinset)
        (fun z=>failMass z q (t (slot (src j))))).symm
    have hRight : (∏ j : J⊕K,weightENN D (t (slot j)))=
        ∏ j : P₁,if j.val∈new then weightENN D (t j) else 1 := by
      have hV : ∀ j : P₁,j.val∈new := fun j=>Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,j.property⟩
      simp only [hV,ite_true]
      exact Fintype.prod_equiv slot _ _ (by intro j; rfl)
    rw [hLeft,one_mul,←hRight]
    exact hX
  have hCell := actual_named_and_private_paid_cell_factorial_with_unit_box_old_density old new hDis
    D (by linarith) β₀ β₁ G hG read accept addr (fun _=>q) hCap key
    oldPin hOld w (fun _=>1) hW measurable_const hOldBound (fun u _=>by simpa only [w,mul_one,Finset.attach_eq_univ] using (le_refl (w u))) hor hHor hProd
  change Measure.map split ((PriorityClockLaw.clockMeasure clockMeasure).restrict (stoppedScopeCell G read accept)) E≤_ at hCell
  simpa only [hUnion,Finset.sdiff_self,Finset.card_empty,pow_zero,mul_one,β₁] using hCell

end
end JSP960.TrueFourCycle
