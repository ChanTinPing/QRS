module

public import CriticalQueryActualLateNativeReferenceClosedCore
public import CriticalQueryReferenceERLaw
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

theorem eventProb_bitfield_prescribed_product (S : Finset E) (q : ℝ)
    (hq : 0≤q) (h1 : q≤1) (x : E→Bool) :
    eventProb (bitField (E:=E) q hq h1) (fun y=>∀ e∈S,y e=x e)=
      ∏ e : ↥S,bernWeight q (x e.val) := by
  let z : ↥S→Bool := fun e=>x e.val
  let A := fun y : ↥S→Bool=>y=z
  let B := fun _ : {e : E // e∉S}→Bool=>True
  have hE : (fun y : E→Bool=>∀ e∈S,y e=x e) =
      (fun y=>A (fun e=>y e.val)∧B (fun e=>y e.val)) := by
    funext y
    apply propext
    constructor
    · intro h
      refine ⟨funext (fun e=>h _ e.property),trivial⟩
    · rintro ⟨h,_⟩ e he
      exact congrFun h ⟨e,he⟩
  rw [hE]
  have hSplit := eventProb_bit_split S q hq h1 A B
  change eventProb (bitField (E:=E) q hq h1) (fun y=>A (fun e=>y e.val)∧B (fun e=>y e.val)) =
    eventProb (bitField (E:=↥S) q hq h1) A *
    eventProb (bitField (E:={e : E // e∉S}) q hq h1) B at hSplit
  rw [hSplit]
  have hB : eventProb (bitField (E:={e : E // e∉S}) q hq h1) B=1 := by
    simpa [eventProb,B] using (bitField (E:={e : E // e∉S}) q hq h1).total
  rw [hB,mul_one]
  unfold A eventProb
  rw [Finset.sum_eq_single z]
  · rw [ite_eq_left rfl]
    rfl
  · intro y _ hy
    exact ite_eq_right hy
  · intro hz
    exact (hz (mem_univ _)).elim

theorem eventProb_bitfield_prescribed_counts (S : Finset E) (q : ℝ)
    (hq : 0≤q) (h1 : q≤1) (x : E→Bool) :
    eventProb (bitField (E:=E) q hq h1) (fun y=>∀ e∈S,y e=x e)=
      q^(S.filter (fun e=>x e=true)).card*(1-q)^(S.filter (fun e=>x e=false)).card := by
  rw [eventProb_bitfield_prescribed_product S q hq h1 x,Finset.prod_coe_sort (f:=fun e=>bernWeight q (x e)) (s:=S)]
  let A := S.filter (fun e=>x e=true)
  let B := S.filter (fun e=>x e=false)
  have hB : S\A=B := by
    ext e
    cases h : x e <;> simp [A,B,h]
  have hAS : A⊆S := filter_subset _ _
  rw [←prod_sdiff hAS,hB]
  have ha : (∏ e∈A,bernWeight q (x e))=q^A.card := by
    rw [←prod_const]
    exact prod_congr rfl (fun e he=>by simp [bernWeight,(mem_filter.mp he).2])
  have hb : (∏ e∈B,bernWeight q (x e))=(1-q)^B.card := by
    rw [←prod_const]
    exact prod_congr rfl (fun e he=>by simp [bernWeight,(mem_filter.mp he).2])
  rw [ha,hb,mul_comm]

def nativeReferenceExteriorPins (R D : Finset V) :
    Finset {e : Finset V // e∉nativeCoreHoleEdges R D} :=
  univ.filter (fun e=>e.val∈R.powersetCard 2)

theorem native_reference_closed_pins_mass_counts (R D : Finset V) (x : Finset V→Bool) (q : ℝ)
    (hq : 0≤q) (h1 : q≤1) :
    let P := nativeReferenceExteriorPins R D
    let z := fun e : {e : Finset V // e∉nativeCoreHoleEdges R D}=>x e.val
    eventProb (bitField (E:={e : Finset V // e∉nativeCoreHoleEdges R D}) q hq h1)
      (native_reference_closed_pins R D x)=
      q^(P.filter (fun e=>z e=true)).card*(1-q)^(P.filter (fun e=>z e=false)).card := by
  intro P z
  have he : native_reference_closed_pins R D x=(fun y=>∀ e∈P,y e=z e) := by
    funext y
    apply propext
    simp only [native_reference_closed_pins,P,nativeReferenceExteriorPins,mem_filter,mem_univ,true_and,z]
  rw [he,eventProb_bitfield_prescribed_counts]

theorem native_reference_exterior_pins_card (R D : Finset V) :
    (nativeReferenceExteriorPins R D).card=R.card.choose 2-(R\D).card.choose 2 := by
  classical
  let P := nativeReferenceExteriorPins R D
  let S := nativeCoreHoleEdges R D
  have hS : S⊆R.powersetCard 2 := by
    intro e he
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans sdiff_subset,(mem_powersetCard.mp he).2⟩
  have hImage : P.image Subtype.val=R.powersetCard 2\S := by
    ext e
    simp only [P,nativeReferenceExteriorPins,mem_image,mem_filter,mem_univ,true_and,mem_sdiff]
    exact ⟨fun ⟨v,hv,he⟩=>⟨he ▸ hv,he ▸ v.property⟩,fun ⟨h₁,h₂⟩=>⟨⟨e,h₂⟩,h₁,rfl⟩⟩
  rw [←card_image_of_injective P Subtype.val_injective,hImage,card_sdiff_of_subset hS,card_powersetCard,card_powersetCard]

#print axioms native_reference_closed_pins_mass_counts
#print axioms native_reference_exterior_pins_card
end
end JSP960.CriticalQuery.FixedSample
