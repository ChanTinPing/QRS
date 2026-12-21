module

public import CriticalQueryActualLateNativeDensityCalibrationTV
public import CriticalQueryReferenceFIFOFullKernel
@[expose] public section

/-! Reference residual after recording exact labelled closed components.
Recording merely the components in the pinned block leaves conditioned
ER in the complement; recording that the list exhausts all cyclic
components imposes the corresponding extra forest predicate. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev nativeCoreHoleEdges (R D : Finset V) : Finset (Finset V) := (R\D).powersetCard 2

set_option maxHeartbeats 1600000 in
theorem native_reference_closed_component_fiber_kernel
    (R D : Finset V) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (Z : ({e : Finset V // e∉nativeCoreHoleEdges R D}→Bool)→Prop)
    (B K : (↥(nativeCoreHoleEdges R D)→Bool)→Prop)
    (hClosed : ∀ x : Finset V→Bool,Z (fun e=>x e.val)→∀ a∈D,∀ b∈R\D,x {a,b}=false)
    (hHead : ∀ x : Finset V→Bool,Z (fun e=>x e.val)→erTriangleFree (R∩D) x)
    (hZ : 0<eventProb (bitField (E:={e : Finset V // e∉nativeCoreHoleEdges R D}) q hq.le h1.le) Z)
    (_hK : 0<eventProb (bitField (E:=↥(nativeCoreHoleEdges R D)) q hq.le h1.le)
      (fun y=>erTriangleFree (R\D) (nativeExtendRosterEdgeBits (R\D) y)∧K y)) :
    let P := bitField (E:=Finset V) q hq.le h1.le
    let S := nativeCoreHoleEdges R D
    let Q := bitField (E:=↥S) q hq.le h1.le
    let A := fun y=>erTriangleFree (R\D) (nativeExtendRosterEdgeBits (R\D) y)∧K y
    eventProb P (fun x=>Z (fun e=>x e.val)∧erTriangleFree R x∧K (fun e=>x e.val)∧B (fun e=>x e.val))/
      eventProb P (fun x=>Z (fun e=>x e.val)∧erTriangleFree R x∧K (fun e=>x e.val))=
      eventProb Q (fun y=>A y∧B y)/eventProb Q A := by
  classical
  dsimp only
  let S := nativeCoreHoleEdges R D
  let A := fun y : ↥S→Bool=>erTriangleFree (R\D) (nativeExtendRosterEdgeBits (R\D) y)∧K y
  let P := bitField (E:=Finset V) q hq.le h1.le
  let Q := bitField (E:=↥S) q hq.le h1.le
  let H := bitField (E:={e : Finset V // e∉S}) q hq.le h1.le
  have hEq (x : Finset V→Bool) (hx : Z (fun e=>x e.val)) : erTriangleFree R x↔
      erTriangleFree (R\D) (nativeExtendRosterEdgeBits (R\D) (fun e=>x e.val)) := by
    rw [triangle_free_split_closed R D x (hClosed x hx),and_iff_right (hHead x hx)]
    exact erTriangleFree_congr_inside (R\D) _ _ (native_extend_roster_matches_edge_bits (R\D) x)
  have hNum : (fun x : Finset V→Bool=>Z (fun e=>x e.val)∧erTriangleFree R x∧K (fun e=>x e.val)∧B (fun e=>x e.val))=
      (fun x : Finset V→Bool=>(A (fun e=>x e.val)∧B (fun e=>x e.val))∧Z (fun e=>x e.val)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨hZ,hTF,hK,hB⟩
      exact ⟨⟨⟨(hEq x hZ).mp hTF,hK⟩,hB⟩,hZ⟩
    · rintro ⟨⟨⟨hTF,hK⟩,hB⟩,hZ⟩
      exact ⟨hZ,(hEq x hZ).mpr hTF,hK,hB⟩
  have hDen : (fun x : Finset V→Bool=>Z (fun e=>x e.val)∧erTriangleFree R x∧K (fun e=>x e.val))=
      (fun x : Finset V→Bool=>A (fun e=>x e.val)∧Z (fun e=>x e.val)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨hZ,hTF,hK⟩
      exact ⟨⟨(hEq x hZ).mp hTF,hK⟩,hZ⟩
    · rintro ⟨⟨hTF,hK⟩,hZ⟩
      exact ⟨hZ,(hEq x hZ).mpr hTF,hK⟩
  change eventProb P _/eventProb P _=eventProb Q (fun y=>A y∧B y)/eventProb Q A
  rw [hNum,hDen]
  have e₁ := eventProb_bit_split S q hq.le h1.le (fun y=>A y∧B y) Z
  have e₂ := eventProb_bit_split S q hq.le h1.le A Z
  change eventProb P (fun x : Finset V→Bool=>(A (fun e=>x e.val)∧B (fun e=>x e.val))∧Z (fun e=>x e.val))=
    eventProb Q (fun y=>A y∧B y)*eventProb H Z at e₁
  change eventProb P (fun x : Finset V→Bool=>A (fun e=>x e.val)∧Z (fun e=>x e.val))=
    eventProb Q A*eventProb H Z at e₂
  rw [e₁,e₂]
  exact mul_div_mul_right _ _ hZ.ne'

/-- Pins in the closed interior and zero cross edges are determined by
the block exterior. No condition is forced on the hidden complement. -/
def native_reference_closed_pins
    (R D : Finset V) (x : Finset V→Bool)
    (w : {e : Finset V // e∉nativeCoreHoleEdges R D}→Bool) : Prop :=
  ∀ e : {e : Finset V // e∉nativeCoreHoleEdges R D},e.val∈R.powersetCard 2→w e=x e.val

omit [Fintype V] in
theorem native_reference_closed_pins_geometry (R D : Finset V) (hD : D⊆R)
    (x y : Finset V→Bool) (hTF : erTriangleFree D x)
    (hCross : ∀ a∈D,∀ b∈R\D,x {a,b}=false)
    (hZ : native_reference_closed_pins R D x (fun e=>y e.val)) :
    (∀ a∈D,∀ b∈R\D,y {a,b}=false) ∧ erTriangleFree (R∩D) y := by
  constructor
  · intro a ha b hb
    have hh := mem_sdiff.mp hb
    have hab : a≠b := fun he=>hh.2 (he ▸ ha)
    have he : ({a,b} : Finset V)∉nativeCoreHoleEdges R D := by
      intro e
      exact (mem_sdiff.mp ((mem_powersetCard.mp e).1 (mem_insert_self a {b}))).2 ha
    have he' : ({a,b} : Finset V)∈R.powersetCard 2 := mem_powersetCard.mpr
      ⟨by simp [insert_subset,hD ha,hh.1],by simp [hab]⟩
    exact (hZ ⟨_,he⟩ he').trans (hCross a ha b hb)
  · rw [inter_eq_right.mpr hD]
    apply (erTriangleFree_congr_inside D x y ?_).mp hTF
    intro e he
    have hS : e⊆D := (mem_powersetCard.mp he).1
    have hCard := (mem_powersetCard.mp he).2
    have hNot : e∉nativeCoreHoleEdges R D := by
      intro he'
      have hne : e.Nonempty := card_pos.mp (by omega)
      obtain ⟨u,hu⟩ := hne
      exact (mem_sdiff.mp ((mem_powersetCard.mp he').1 hu)).2 (hS hu)
    exact (hZ ⟨e,hNot⟩ (mem_powersetCard.mpr ⟨hS.trans hD,hCard⟩)).symm

theorem native_reference_closed_pins_positive (R D : Finset V) (x : Finset V→Bool)
    (q : ℝ) (hq : 0<q) (h1 : q<1) :
    0<eventProb (bitField (E:={e : Finset V // e∉nativeCoreHoleEdges R D}) q hq.le h1.le)
      (native_reference_closed_pins R D x) := by
  exact eventProb_of_positive_atom _ _ (fun e=>x e.val) (fun _ _=>rfl)
    (er_bit_atom_positive hq h1 _)

#print axioms native_reference_closed_component_fiber_kernel
#print axioms native_reference_closed_pins_geometry
end
end JSP960.CriticalQuery.FixedSample
