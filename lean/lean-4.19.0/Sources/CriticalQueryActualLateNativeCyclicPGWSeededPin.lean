module

public import CriticalQuerySeededReferenceCanvasTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
set_option maxHeartbeats 4200000 in
theorem native_seeded_pair_pins (F : Finset (V×V)) (S : Finset V)
    (hF : nativePairsWellFormed F) (hS : ∀ e∈F,e.1∈S∧e.2∈S)
    (q : ℝ) (hq : 0<q) (h1 : q<1) :
    ∃ Z : Finset (Finset V),∃ A : (↥Z→Bool)→Prop,
      (∀ e∈Z,e.card=2∧e⊆S) ∧
      0<eventProb (bitField (E:=↥Z) q hq.le h1.le) A ∧
      (∀ x,seededPinClause A x→seededOrderedOf (Z.filter (fun e=>x e=true))=F) := by
  let Z := S.powersetCard 2
  let b : ↥Z→Bool := fun e=>decide (e.val∈seededUnorder F)
  let A := fun w : ↥Z→Bool=>w=b
  have hZ (e : Finset V) (he : e∈Z) : e.card=2∧e⊆S := (mem_powersetCard.mp he).symm
  have hA : 0<eventProb (bitField (E:=↥Z) q hq.le h1.le) A := by
    have h : eventProb (bitField (E:=↥Z) q hq.le h1.le) A=(bitField (E:=↥Z) q hq.le h1.le).mass b :=
      native_eventProb_atom_mass _ _
    rw [h]
    change 0<∏ e,bernWeight q (b e)
    apply prod_pos
    intro e _
    cases he : b e
    · simpa [he,bernWeight] using sub_pos.mpr h1
    · simpa [he,bernWeight] using hq
  refine ⟨Z,A,hZ,hA,?_⟩
  intro x hx
  have hx' : (fun e : ↥Z=>x e.val)=b := hx
  have hCompat : seededUnorder F⊆Z := by
    rintro E he
    obtain ⟨⟨a,b'⟩,h,rfl⟩ := mem_image.mp he
    have ha := (hS (a,b') h).1
    have hb := (hS (a,b') h).2
    have hn := (hF a b' h).1
    exact mem_powersetCard.mpr ⟨by simp [insert_subset,ha,hb],by simp [hn]⟩
  have hFilter : Z.filter (fun e=>x e=true)=seededUnorder F := by
    ext e
    constructor
    · intro he
      obtain ⟨hE,hx⟩ := mem_filter.mp he
      have hb := congrFun hx' (⟨e,hE⟩ : ↥Z)
      have h' : decide (e∈seededUnorder F)=true := hb.symm.trans hx
      exact decide_eq_true_eq.mp h'
    · intro he
      have hE := hCompat he
      have hb := congrFun hx' (⟨e,hE⟩ : ↥Z)
      exact mem_filter.mpr ⟨hE,hb.trans (decide_eq_true_eq.mpr he)⟩
  rw [hFilter,seeded_ordered_unorder F (fun e he=>(hF e.1 e.2 he).1)]
  unfold symmetrizeOrderedPairs
  ext ⟨x,y⟩
  constructor
  · intro hp
    rcases mem_union.mp hp with h|h
    · exact h
    · obtain ⟨⟨a,b⟩,hh,he⟩ := mem_image.mp h
      change (b,a)=(x,y) at he
      cases he
      exact (hF _ _ hh).2
  · exact mem_union_left _

#print axioms native_seeded_pair_pins
end
end JSP960.CriticalQuery.FixedSample
