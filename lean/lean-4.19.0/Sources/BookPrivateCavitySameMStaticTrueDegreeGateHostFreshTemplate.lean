module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostOrientedCode
public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalPaidCases
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateSlotArc {s : ℕ} (P : Fin s → ℕ×ℕ) (x : Fin s × Bool) : Edge :=
  (if x.2 then (P x.1).1 else (P x.1).2,x.1.val+2)

def degreeGateSlotTemplate {s : ℕ} (P : Fin s → ℕ×ℕ) : Finset Edge :=
  insert (0,1) (Finset.univ.image (degreeGateSlotArc P))

theorem degree_gate_slot_arc_injective {s : ℕ} (P : Fin s → ℕ×ℕ)
    (hP : ∀ i, (P i).1 ≠ (P i).2) :
    Function.Injective (degreeGateSlotArc P) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hI : i=j := by
    apply Fin.ext
    have hS := congrArg Prod.snd h
    simp only [degreeGateSlotArc, Nat.add_right_cancel_iff] at hS
    exact hS
  subst j
  have hX := congrArg Prod.fst h
  cases b <;> cases c <;> simp_all [degreeGateSlotArc]
  exact hP i h.symm

theorem degree_gate_slot_template_card {s : ℕ} (P : Fin s → ℕ×ℕ)
    (hP : ∀ i, (P i).1 ≠ (P i).2) : (degreeGateSlotTemplate P).card = 1+2*s := by
  have hroot : (0,1) ∉ Finset.univ.image (degreeGateSlotArc P) := by
    rintro h
    obtain ⟨x,_,hx⟩ := mem_image.mp h
    have hs := congrArg Prod.snd hx
    change x.1.val+2=1 at hs
    omega
  rw [degreeGateSlotTemplate,card_insert_of_not_mem hroot,
    card_image_of_injective _ (degree_gate_slot_arc_injective P hP)]
  simp [Nat.mul_comm,Nat.add_comm]

theorem degree_gate_slot_template_legal {s : ℕ} (P : Fin s → ℕ×ℕ)
    (hP : ∀ i, (P i).1 < i.val+2 ∧ (P i).2 < i.val+2) :
    ∀ e∈degreeGateSlotTemplate P,e.1<e.2 ∧ e.2<s+2 := by
  intro e he
  rcases mem_insert.mp he with rfl|he
  · norm_num
  · obtain ⟨x,_,rfl⟩ := mem_image.mp he
    obtain ⟨i,b⟩ := x
    have hi := i.isLt
    cases b <;> simp [degreeGateSlotArc,hP i,hi]

theorem degree_gate_slot_template_with_chord {s : ℕ} (P : Fin s → ℕ×ℕ)
    (hP : ∀ i, (P i).1 ≠ (P i).2) (x : Edge) (hx : x∉degreeGateSlotTemplate P) :
    (insert x (degreeGateSlotTemplate P)).card = 2+2*s := by
  rw [card_insert_of_not_mem hx,degree_gate_slot_template_card P hP]
  omega

theorem degree_gate_slot_template_all_vertices {s : ℕ} (P : Fin s → ℕ×ℕ)
    (hP : ∀ i, (P i).1 < i.val+2 ∧ (P i).2 < i.val+2) :
    degreeGateEdgeVertices (degreeGateSlotTemplate P) = Finset.range (s+2) := by
  ext x
  simp only [degreeGateEdgeVertices,mem_biUnion,mem_insert,mem_singleton,mem_range]
  constructor
  · rintro ⟨e,he,hr|hr⟩
    · exact hr ▸ ((degree_gate_slot_template_legal P hP e he).1.trans
        (degree_gate_slot_template_legal P hP e he).2)
    · exact hr ▸ (degree_gate_slot_template_legal P hP e he).2
  · intro hx
    by_cases h₁ : x<2
    · exact ⟨(0,1),mem_insert_self _ _,by change x=0 ∨ x=1; omega⟩
    · let i : Fin s := ⟨x-2,by omega⟩
      refine ⟨degreeGateSlotArc P (i,true),mem_insert_of_mem
        (mem_image_of_mem _ (mem_univ _)),Or.inr ?_⟩
      change x=i.val+2
      dsimp [i]
      omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
