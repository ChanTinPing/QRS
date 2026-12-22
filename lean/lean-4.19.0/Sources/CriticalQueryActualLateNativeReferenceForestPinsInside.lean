module

public import CriticalQueryActualLateNativeReferenceForestPins
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_reference_exterior_ones_inside
    (R D : Finset V) (hD : D⊆R) (x : Finset V→Bool)
    (hCross : ∀ a∈D,∀ b∈R\D,x {a,b}=false) :
    ((nativeReferenceExteriorPins R D).filter (fun e=>x e.val=true)).card=
      ((D.powersetCard 2).filter (fun e=>x e=true)).card := by
  classical
  let S := nativeCoreHoleEdges R D
  let P := (nativeReferenceExteriorPins R D).filter (fun e=>x e.val=true)
  have hImage : P.image Subtype.val=(D.powersetCard 2).filter (fun e=>x e=true) := by
    ext e
    simp only [P,nativeReferenceExteriorPins,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨d,hd⟩,⟨hR,hx⟩,rfl⟩
      change d∉S at hd
      simp only at hR hx
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hR).2
      have ha : a∈R := (mem_powersetCard.mp hR).1 (mem_insert_self _ _)
      have hb : b∈R := (mem_powersetCard.mp hR).1 (mem_insert_of_mem (mem_singleton_self _))
      by_cases hA : a∈D <;> by_cases hB : b∈D
      · exact ⟨mem_powersetCard.mpr ⟨by simp [insert_subset,hA,hB],by simp [hab]⟩,hx⟩
      · exact False.elim (Bool.false_ne_true ((hCross a hA b (mem_sdiff.mpr ⟨hb,hB⟩)).symm.trans hx))
      · have he := hCross b hB a (mem_sdiff.mpr ⟨ha,hA⟩)
        rw [show ({b,a}:Finset V)={a,b} by ext y; simp [or_comm]] at he
        exact False.elim (Bool.false_ne_true (he.symm.trans hx))
      · exact False.elim (hd (mem_powersetCard.mpr ⟨by simp [insert_subset,ha,hb,hA,hB],by simp [hab]⟩))
    · rintro ⟨hD',hx⟩
      have hC := (mem_powersetCard.mp hD').2
      have hNot : e∉S := by
        intro h
        obtain ⟨a,ha⟩:=card_pos.mp (show 0<e.card by rw [hC]; decide)
        exact (mem_sdiff.mp ((mem_powersetCard.mp h).1 ha)).2 ((mem_powersetCard.mp hD').1 ha)
      exact ⟨⟨e,hNot⟩,⟨mem_powersetCard.mpr ⟨(mem_powersetCard.mp hD').1.trans hD,hC⟩,hx⟩,rfl⟩
  change P.card=_
  rw [←card_image_of_injective P Subtype.val_injective,hImage]

theorem native_reference_closed_pins_mass_inside
    (R D : Finset V) (hD : D⊆R) (x : Finset V→Bool)
    (hCross : ∀ a∈D,∀ b∈R\D,x {a,b}=false) (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    let F := ((D.powersetCard 2).filter (fun e=>x e=true)).card
    eventProb (bitField (E:={e : Finset V // e∉nativeCoreHoleEdges R D}) q hq h1)
      (native_reference_closed_pins R D x)=
      q^F*(1-q)^(R.card.choose 2-(R\D).card.choose 2-F) := by
  intro F
  let P := nativeReferenceExteriorPins R D
  have hM := native_reference_closed_pins_mass_counts R D x q hq h1
  dsimp only at hM
  rw [hM,native_reference_exterior_ones_inside R D hD x hCross]
  have hZ : (P.filter (fun e=>x e.val=false)).card=
      P.card-(P.filter (fun e=>x e.val=true)).card := by
    rw [←card_sdiff_of_subset (filter_subset _ _)]
    congr 1
    ext e
    cases h : x e.val <;> simp [h]
  change q^F*(1-q)^(P.filter (fun e=>x e.val=false)).card=_
  rw [hZ,native_reference_exterior_ones_inside R D hD x hCross]
  rw [native_reference_exterior_pins_card]

#print axioms native_reference_closed_pins_mass_inside
end
end JSP960.CriticalQuery.FixedSample
