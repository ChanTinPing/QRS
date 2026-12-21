module

public import TrueFourCycleNativeLateOrdinaryChamber
public import TrueFourCycleNativeLateActualDeepProgram
@[expose] public section

/-! A fixed decoded chart has a finite phase plan (per old marked
endpoint, not per paid clock), followed by an interleaving of
fixed strictly descending chains. This counts the entire union,
rather than paying an extra factorial for the clock order. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 5900000 in
theorem fixed_clock_bank_descending_order_union
    {Y P A K J : Type*} [MeasurableSpace Y] [Fintype P] [Fintype A] [Fintype K] [Fintype J]
    (μ : Measure Y) (E : Set Y) (F : P→Set Y)
    (covered : ∀ y∈E,∃ p,y∈F p)
    (clock : P→Y→A⊕K→ℝ)
    (owner : A→J) (pos : A→ℕ) (idx : K→ℕ)
    (hRank : ∀ a b,owner a=owner b→pos a=pos b→a=b)
    (hIdx : Function.Injective idx)
    (inj : ∀ p y,y∈F p→Function.Injective (clock p y))
    (hOld : ∀ p y,y∈F p→∀ a b,owner a=owner b→pos a<pos b→
      clock p y (.inl b)<clock p y (.inl a))
    (hNew : ∀ p y,y∈F p→∀ a b,idx a < idx b→clock p y (.inr b)<clock p y (.inr a))
    (bound : ℝ≥0∞)
    (hCell : ∀ p (ord : A⊕K ≃ Fin (Fintype.card A+Fintype.card K)),
      μ (F p∩{y | StrictMono (clock p y∘ord.symm)})≤bound) :
    μ E ≤ (Fintype.card P : ℝ≥0∞)*(((Fintype.card J : ℝ≥0∞)+1)^
      (Fintype.card A+Fintype.card K)*bound) := by
  classical
  let d := Fintype.card A+Fintype.card K
  let ix : A⊕K≃Fin d := (Fintype.equivFin (A⊕K)).trans
    (finCongr (Fintype.card_sum (α:=A) (β:=K)))
  let chain : A⊕K→J⊕Unit := Sum.elim (Sum.inl∘owner) (fun _=>.inr ())
  let u := Finset.univ.sup pos
  let v := Finset.univ.sup idx
  let rank : A⊕K→ℕ := Sum.elim (fun a=>u-pos a) (fun k=>v-idx k)
  have hU (a : A) : pos a≤u := Finset.le_sup (f:=pos) (Finset.mem_univ a)
  have hV (k : K) : idx k≤v := Finset.le_sup (f:=idx) (Finset.mem_univ k)
  have hRank' (a b : A⊕K) (h : chain a=chain b) (hR : rank a=rank b) : a=b := by
    cases a <;> cases b
    · rename_i a b
      change Sum.inl (owner a) = (Sum.inl (owner b) : J⊕Unit) at h
      change u-pos a=u-pos b at hR
      exact congrArg Sum.inl (hRank a b (Sum.inl.inj h) (by have := hU a; have := hU b; omega))
    · cases h
    · cases h
    · rename_i a b
      change v-idx a=v-idx b at hR
      exact congrArg Sum.inr (hIdx (by have := hV a; have := hV b; omega))
  obtain ⟨word,hWord,hOrder⟩ := fixed_rank_chain_words (chain∘ix.symm) (rank∘ix.symm)
    (fun a b h₁ h₂=>ix.symm.injective (hRank' _ _ h₁ h₂))
  have hEach (p : P) : μ (F p)≤((Fintype.card (J⊕Unit) : ℝ≥0∞)^d)*bound := by
    apply measure_paid_event_with_fixed_chain_chronologies (chain∘ix.symm) word hWord μ (F p)
      (fun y=>clock p y∘ix.symm) (fun y hy=>(inj p y hy).comp ix.symm.injective) _ bound
      (fun σ=>hCell p (ix.trans σ.val.symm))
    intro y hy j
    apply List.pairwise_iff_get.mpr
    intro i k hik
    let a := (word j).get i
    let b := (word j).get k
    have hR : rank (ix.symm a)<rank (ix.symm b) := List.pairwise_iff_get.mp (hOrder j) i k hik
    have hS : chain (ix.symm a)=chain (ix.symm b) :=
      ((hWord j a).mp (List.get_mem _ _)).trans ((hWord j b).mp (List.get_mem _ _)).symm
    change clock p y (ix.symm a)<clock p y (ix.symm b)
    generalize ha : ix.symm a = u₀ at hR hS ⊢
    generalize hb : ix.symm b = v₀ at hR hS ⊢
    cases u₀ <;> cases v₀
    · rename_i a b
      change Sum.inl (owner a) = (Sum.inl (owner b) : J⊕Unit) at hS
      change u-pos a<u-pos b at hR
      exact hOld p y hy b a (Sum.inl.inj hS).symm (by have := hU a; have := hU b; omega)
    · cases hS
    · cases hS
    · rename_i a b
      change v-idx a<v-idx b at hR
      exact hNew p y hy b a (by have := hV a; have := hV b; omega)
  have hSub : E⊆⋃ p,F p := fun y hy=>Set.mem_iUnion.mpr (covered y hy)
  calc
    _ ≤ μ (⋃ p,F p) := measure_mono hSub
    _ ≤ ∑ p,μ (F p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : P,((Fintype.card (J⊕Unit) : ℝ≥0∞)^d)*bound :=
      Finset.sum_le_sum (fun p _=>hEach p)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_sum,Fintype.card_unit,
        Nat.cast_add,Nat.cast_one,d]

end
end JSP960.TrueFourCycle
