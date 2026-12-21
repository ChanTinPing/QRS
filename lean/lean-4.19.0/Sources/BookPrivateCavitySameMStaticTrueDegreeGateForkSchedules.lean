module

public import BookPrivateCavitySameMStaticTrueDegreeGateForkTrunk
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.PriorityClockLaw
open scoped Classical
noncomputable section

abbrev DegreeGateForkSlots (k l r : ℕ) := (Fin l ⊕ Fin r) ⊕ Fin k

def DegreeGateForkOrdered {k l r : ℕ} {A : Type*} [Preorder A]
    (f : DegreeGateForkSlots k l r→A) : Prop :=
  StrictMono (fun i=>f (.inl (.inl i))) ∧ StrictMono (fun i=>f (.inl (.inr i))) ∧
    StrictMono (fun i=>f (.inr i)) ∧ ∀ i j,f (.inl i)<f (.inr j)

def degreeGateForkSchedules (k l r : ℕ) : Finset (Fin (l+r+k) ≃ DegreeGateForkSlots k l r) :=
  Finset.univ.filter (fun e=>DegreeGateForkOrdered e.symm)

theorem degree_gate_fork_slots_card (k l r : ℕ) :
    Fintype.card (DegreeGateForkSlots k l r)=l+r+k := by simp [DegreeGateForkSlots]

theorem degree_gate_card_chamber {I : Type*} [Fintype I] {m : ℕ}
    (hm : Fintype.card I=m) {x : I→ℝ} (hx : Function.Injective x) :
    ∃ e : Fin m ≃ I,x∈chamber e := by
  letI : LinearOrder I := LinearOrder.lift' x hx
  let e := Fintype.orderIsoFinOfCardEq I hm
  exact ⟨e.toEquiv,e.strictMono⟩

theorem degree_gate_fork_schedule_cover (k l r : ℕ) (x : DegreeGateForkSlots k l r→ℝ)
    (hOrd : DegreeGateForkOrdered x) (hx : Function.Injective x) :
    x∈rankingEvent (degreeGateForkSchedules k l r) := by
  obtain ⟨e,he⟩ := degree_gate_card_chamber (degree_gate_fork_slots_card k l r) hx
  have hMono : StrictMono (x∘e) := he
  rw [rankingEvent,Set.mem_iUnion]
  refine ⟨⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,hMono⟩
  have hLt (a b : DegreeGateForkSlots k l r) (h : x a<x b) : e.symm a<e.symm b := by
    apply hMono.lt_iff_lt.mp
    simpa [Function.comp_apply] using h
  exact ⟨fun i j h=>hLt _ _ (hOrd.1 h),fun i j h=>hLt _ _ (hOrd.2.1 h),
    fun i j h=>hLt _ _ (hOrd.2.2.1 h),fun i j=>hLt _ _ (hOrd.2.2.2 i j)⟩

theorem degree_gate_fork_schedule_card (k l r : ℕ) :
    (degreeGateForkSchedules k l r).card≤(l+r).choose l := by
  by_cases hEmpty : (degreeGateForkSchedules k l r).Nonempty
  · obtain ⟨e₀,he₀⟩ := hEmpty
    let U (e : Fin (l+r+k) ≃ DegreeGateForkSlots k l r) :=
      Finset.univ.image (fun i : Fin l ⊕ Fin r=>e.symm (.inl i))
    let L (e : Fin (l+r+k) ≃ DegreeGateForkSlots k l r) :=
      Finset.univ.image (fun i : Fin l=>e.symm (.inl (.inl i)))
    have hLcard e : (L e).card=l := by
      unfold L 
      rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : Fin l=>e.symm (.inl (.inl i))) from e.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)),
        Finset.card_univ,Fintype.card_fin]
    have hUcard e : (U e).card=l+r := by
      unfold U 
      rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : Fin l ⊕ Fin r=>e.symm (.inl i)) from e.symm.injective.comp Sum.inl_injective),
        Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    have hLower (e : Fin (l+r+k) ≃ DegreeGateForkSlots k l r)
        (he : e∈degreeGateForkSchedules k l r) :
        ∀ i∈U e,∀ j ≤ i,j∈U e := by
      intro i hi j hj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      have hO := (mem_filter.mp he).2
      cases hJ : e j with
      | inl b => exact mem_image.mpr ⟨b,mem_univ _,by rw [←hJ,Equiv.symm_apply_apply]⟩
      | inr b =>
        have h := hO.2.2.2 a b
        rw [←hJ,Equiv.symm_apply_apply] at h
        exact False.elim (not_lt_of_ge hj h)
    have hSame (e : Fin (l+r+k) ≃ DegreeGateForkSlots k l r)
        (he : e∈degreeGateForkSchedules k l r) : U e=U e₀ := by
      have hs : U e⊆U e₀ ∨ U e₀⊆U e := by
        apply or_iff_not_imp_left.mpr
        intro h
        obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp h
        intro y hy
        exact hLower e he x hx y (by
          by_contra hyx
          exact hx' (hLower e₀ he₀ y hy x (le_of_lt (lt_of_not_ge hyx))))
      rcases hs with h|h
      · exact Finset.eq_of_subset_of_card_le h (by rw [hUcard,hUcard])
      · exact (Finset.eq_of_subset_of_card_le h (by rw [hUcard,hUcard])).symm
    have hLeftSub e : L e⊆U e := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨.inl i,mem_univ _,rfl⟩
    calc
      _ ≤ ((U e₀).powersetCard l).card := by
        apply Finset.card_le_card_of_injOn L
        · intro e he
          exact Finset.mem_powersetCard.mpr ⟨(hLeftSub e).trans (hSame e he).le,hLcard e⟩
        · intro e he f hf hEq
          have he' : DegreeGateForkOrdered e.symm := (mem_filter.mp he).2
          have hf' : DegreeGateForkOrdered f.symm := (mem_filter.mp hf).2
          have hUI : U e=U f := (hSame e he).trans (hSame f hf).symm
          let R (e : Fin (l+r+k) ≃ DegreeGateForkSlots k l r) :=
            Finset.univ.image (fun i : Fin r=>e.symm (.inl (.inr i)))
          let T (e : Fin (l+r+k) ≃ DegreeGateForkSlots k l r) :=
            Finset.univ.image (fun i : Fin k=>e.symm (.inr i))
          have hRC e : R e=U e\L e := by
            ext j
            simp only [R,U,L,mem_image,mem_univ,true_and,mem_sdiff]
            constructor
            · rintro ⟨i,rfl⟩
              exact ⟨⟨.inr i,rfl⟩,fun ⟨u,h⟩=>by cases e.symm.injective h⟩
            · rintro ⟨⟨i,rfl⟩,hi⟩
              rcases i with i|i
              · exact False.elim (hi ⟨i,rfl⟩)
              · exact ⟨i,rfl⟩
          have hTC e : T e=(U e)ᶜ := by
            ext j
            simp only [T,U,mem_image,mem_univ,true_and,Finset.mem_compl]
            constructor
            · rintro ⟨i,rfl⟩ ⟨j,h⟩
              cases e.symm.injective h
            · intro h
              cases heJ : e j with
              | inl i => exact False.elim (h ⟨i,by rw [←heJ,Equiv.symm_apply_apply]⟩)
              | inr i => exact ⟨i,by rw [←heJ,Equiv.symm_apply_apply]⟩
          have hR : R e=R f := by rw [hRC,hRC,hUI,hEq]
          have hT : T e=T f := by rw [hTC,hTC,hUI]
          have hRcard e : (R e).card=r := by
            unfold R
            rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : Fin r=>e.symm (.inl (.inr i))) from e.symm.injective.comp (Sum.inl_injective.comp Sum.inr_injective)),
              Finset.card_univ,Fintype.card_fin]
          have hTcard e : (T e).card=k := by
            unfold T
            rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : Fin k=>e.symm (.inr i)) from e.symm.injective.comp Sum.inr_injective),
              Finset.card_univ,Fintype.card_fin]
          have hSlot {d : ℕ} (A : Finset (Fin (l+r+k))) (hA : A.card=d) (u v : Fin d→Fin (l+r+k))
              (hu : StrictMono u) (hv : StrictMono v) (huA : ∀ i,u i∈A) (hvA : ∀ i,v i∈A) : u=v :=
            (Finset.orderEmbOfFin_unique hA huA hu).trans (Finset.orderEmbOfFin_unique hA hvA hv).symm
          suffices h : e.symm=f.symm by exact congrArg Equiv.symm h
          apply Equiv.ext
          intro i
          rcases i with (i|i)|i
          · exact congrFun (hSlot (L e) (hLcard e) _ _ he'.1 hf'.1
              (fun i=>mem_image.mpr ⟨i,mem_univ _,rfl⟩)
              (fun i=>hEq.symm ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩)) i
          · exact congrFun (hSlot (R e) (hRcard e) _ _ he'.2.1 hf'.2.1
              (fun i=>mem_image.mpr ⟨i,mem_univ _,rfl⟩)
              (fun i=>hR.symm ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩)) i
          · exact congrFun (hSlot (T e) (hTcard e) _ _ he'.2.2.1 hf'.2.2.1
              (fun i=>mem_image.mpr ⟨i,mem_univ _,rfl⟩)
              (fun i=>hT.symm ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩)) i
      _ = _ := by rw [Finset.card_powersetCard,hUcard]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty,Finset.card_empty]
    exact Nat.zero_le _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
