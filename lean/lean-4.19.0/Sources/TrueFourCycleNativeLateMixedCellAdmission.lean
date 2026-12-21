module

public import TrueFourCycleNativeLateMixedPaidCell
public import TrueFourCycleNativeLateMixedBankLayout
@[expose] public section

/-! Exact event admission for the quantitative stopped-cell
bound. Every fresh row is certified on the original array.
The split only projects already designated independent slots;
it never conditions on a future assay or fills a queried slot. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {J P O : Type*} {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer)
local notation "Addr" => Address (HostEdge g) g (trimOffers os ban) B
local instance (a : Addr) : DecidablePred (fun q=>q∈Cone a) := Classical.decPred _

theorem native_fresh_cone_condition_iff_literal_row_part
    (a : Addr) (fuel : ℕ) (hCap : a.1.history.back.length+fuel≤B)
    (cut : ℝ) (get : Addr→ℝ) :
    (fun z : {q // q∈Cone a}=>get z.val)∈freshCandidateConeMass a fuel cut ↔
      (get a<cut → rawFailed a fuel get) := by
  classical
  change (get a<cut → rawFailed a fuel
    (fillUnread (fun q=>q∈Cone a) (fun z=>get z.val))) ↔ _
  have hAgree (z : Addr) (hz : z∈Cone a) :
      fillUnread (fun q=>q∈Cone a) (fun z=>get z.val) z=get z := by simp [fillUnread,hz]
  apply imp_congr_right
  intro _
  unfold rawFailed
  rw [branch_congr a fuel hCap _ _ hAgree]

theorem actual_paid_rows_admit_the_mixed_chamber_event
    [DecidableEq O] {m : ℕ} (old : Finset (Fin m))
    (read : Finset O) (r : J→List Addr)
    (fuel : J→ℕ) (slot : J→{j : Fin m // j∉old})
    (hCap : ∀ j a,a∈r j→a.1.history.back.length+fuel j≤B)
    (oldPin : ({o : O // o∈read}→ℝ)→({j : Fin m // j∈old}→ℝ))
    (p : {j : Fin m // j∉old}→O) (b : J→Addr→O)
    (x : O→ℝ) :
    let I := Σ j : J,{a // a∈r j}
    let a (i : I) := i.2.val
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : O=>ℝ) (fun o=>o∈read)
    let z := split x
    let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m=>ℝ) (fun j=>j∈old)
    let t := S.symm (oldPin z.1,x∘p)
    ∀ (key : {j : Fin m // j∉old}⊕(Σ i : I,{q // q∈Cone (a i)})↪{o : O // o∉read}),
    (∀ j,(key (.inl j)).val=p j) →
    (∀ i (w : {q // q∈Cone (a i)}),(key (.inr ⟨i,w⟩)).val=b i.1 w.val) →
    StrictMono t → (∀ j,t j∈Icc (0:ℝ) 1) →
    (∀ j,privateRowPass (r j) (fuel j) (x (p (slot j))) (x∘b j)) →
    let pin (j : {j : Fin m // j∉old}) := z.2 (key (.inl j))
    (StrictMono (S.symm (oldPin z.1,pin)) ∧ ∀ j,S.symm (oldPin z.1,pin) j∈Icc (0:ℝ) 1) ∧
    ∀ i : I,(fun w : {q // q∈Cone (a i)}=>z.2 (key (.inr ⟨i,w⟩)))∈
      freshCandidateConeMass (a i) (fuel i.1) (pin (slot i.1)) := by
  classical
  intro I a split z S t key hP hB hOrder hUnit hPay pin
  have hPin : pin=x∘p := by
    funext j
    change x (key (.inl j)).val = x (p j)
    rw [hP]
  rw [hPin]
  refine ⟨⟨hOrder,hUnit⟩,?_⟩
  intro i
  have hGet : (fun w : {q // q∈Cone (a i)}=>z.2 (key (.inr ⟨i,w⟩)))=
      fun w=>x (b i.1 w.val) := by
    funext j
    change x (key (.inr ⟨i,j⟩)).val = x (b i.1 j.val)
    rw [hB]
  rw [hGet]
  apply (native_fresh_cone_condition_iff_literal_row_part ban (a i) _ (hCap i.1 _ i.2.property) _
    (x∘b i.1)).mpr
  exact (private_row_pass_iff _ _ _ _).mp (hPay i.1) (a i) i.2.property

end
end JSP960.TrueFourCycle
