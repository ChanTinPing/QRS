module

public import TrueFourCycleNativeLateChainInterleavings
public import TrueFourCycleNativeLateFixedOldPinProjection
@[expose] public section

/-! Reindex the old and fresh banks by one increasing clock order.
This partition is computed from the chosen interleaving, not a
further choice of which clocks were old. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

variable {A K : Type*} {m : ℕ}

def oldSlotsOfOrder (ord : A⊕K≃Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun i=>(ord.symm i).isLeft)

theorem mem_old_slots_iff (ord : A⊕K≃Fin m) (i : Fin m) :
    i∈oldSlotsOfOrder ord ↔ ∃ a,ord (.inl a)=i := by
  simp only [oldSlotsOfOrder,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    cases hAt : ord.symm i with
    | inl a => exact ⟨a,(congrArg ord hAt).symm.trans (ord.apply_symm_apply i)⟩
    | inr a => simp [hAt] at h
  · rintro ⟨a,rfl⟩
    simp

theorem mem_fresh_slots_iff (ord : A⊕K≃Fin m) (i : Fin m) :
    i∉oldSlotsOfOrder ord ↔ ∃ a,ord (.inr a)=i := by
  constructor
  · intro h
    cases hAt : ord.symm i with
    | inl a => exact (h ((mem_old_slots_iff ord i).mpr
        ⟨a,(congrArg ord hAt).symm.trans (ord.apply_symm_apply i)⟩)).elim
    | inr a => exact ⟨a,(congrArg ord hAt).symm.trans (ord.apply_symm_apply i)⟩
  · rintro ⟨a,rfl⟩
    simp [oldSlotsOfOrder]

def oldPaymentEquiv (ord : A⊕K≃Fin m) : A≃{i // i∈oldSlotsOfOrder ord} :=
  Equiv.ofBijective (fun a=>⟨ord (.inl a),(mem_old_slots_iff ord _).mpr ⟨a,rfl⟩⟩) ⟨
    fun a b h=>Sum.inl.inj (ord.injective (congrArg Subtype.val h)),
    fun i=>by
      obtain ⟨a,ha⟩ := (mem_old_slots_iff ord _).mp i.property
      exact ⟨a,Subtype.ext ha⟩⟩

def freshPaymentEquiv (ord : A⊕K≃Fin m) : K≃{i // i∉oldSlotsOfOrder ord} :=
  Equiv.ofBijective (fun a=>⟨ord (.inr a),(mem_fresh_slots_iff ord _).mpr ⟨a,rfl⟩⟩) ⟨
    fun a b h=>Sum.inr.inj (ord.injective (congrArg Subtype.val h)),
    fun i=>by
      obtain ⟨a,ha⟩ := (mem_fresh_slots_iff ord _).mp i.property
      exact ⟨a,Subtype.ext ha⟩⟩

theorem oldSlotsOfOrder_card [Fintype A] (ord : A⊕K≃Fin m) :
    (oldSlotsOfOrder ord).card=Fintype.card A := by
  rw [←Fintype.card_coe]
  exact Fintype.card_congr (oldPaymentEquiv ord).symm

theorem actual_order_from_paid_injective_values [Fintype A] [Fintype K]
    (value : A⊕K→ℝ) (hValue : Function.Injective value) :
    ∃ ord : A⊕K≃Fin (Fintype.card A+Fintype.card K),StrictMono (value∘ord.symm) := by
  let d := Fintype.card A+Fintype.card K
  let e₀ : A⊕K≃Fin (Fintype.card (A⊕K)) := Fintype.equivFin _
  let e : A⊕K≃Fin d := e₀.trans (finCongr (Fintype.card_sum (α:=A) (β:=K)))
  obtain ⟨σ,hσ⟩ := injective_clocks_have_chronological_permutation (value∘e.symm)
    (hValue.comp e.symm.injective)
  exact ⟨e.trans σ.symm,hσ⟩

end
end JSP960.TrueFourCycle
