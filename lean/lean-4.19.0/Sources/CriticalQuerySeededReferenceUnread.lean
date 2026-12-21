module

public import CriticalQuerySeededReferenceGeometry
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem reference_bit_independent_invariant_event {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (q : ℝ) (hq : 0≤q) (hq1 : q≤1) (A : (E→Bool)→Prop)
    (hA : ∀ x y,(∀ j,j≠e→x j=y j)→(A x↔A y)) :
    let P := bitField (E:=E) q hq hq1
    eventProb P (fun x=> A x ∧ x e=true)=q*eventProb P A := by
  dsimp only
  let S : Finset E := {e}
  let z₀ : ↥S := ⟨e,by simp [S]⟩
  let ext (z : {j // j∉S}→Bool) (j : E) := if h : j∉S then z ⟨j,h⟩ else false
  let B (z : {j // j∉S}→Bool) := A (ext z)
  let P := bitField (E:=E) q hq hq1
  have hEq (x : E→Bool) : A x=B (fun j=>x j.val) := propext (hA x _ (fun j hj=>by
    have hN : j∉S := by simpa [S] using hj
    simp [ext,hN]))
  have h1 := eventProb_bit_split S q hq hq1 (fun x=>x z₀=true) B
  have h2 := eventProb_bit_split S q hq hq1 (fun _=>True) B
  dsimp only at h1 h2
  change eventProb P (fun x=>x e=true ∧ B (fun j=>x j.val))=_ at h1
  change eventProb P (fun x=>True ∧ B (fun j=>x j.val))=_ at h2
  have hq' : eventProb (bitField (E:=↥S) q hq hq1) (fun x=>x z₀=true)=q := by
    have h := eventProb_all_present S q hq hq1
    have he : (fun x : E→Bool => allPresent S x)=(fun x=>x e=true) := by
      funext x
      apply propext
      simp [allPresent,S]
    change eventProb (bitField (E:=E) q hq hq1) (fun x=>allPresent S x)=q^S.card at h
    rw [he,show S.card=1 by simp [S],pow_one] at h
    exact (eventProb_bit_restrict S q hq hq1 (fun x=>x z₀=true)).symm.trans h
  rw [hq'] at h1
  simp only [true_and,eventProb_true,one_mul,←hEq] at h2
  rw [←h2] at h1
  simpa only [←hEq,and_comm] using h1

variable {V : Type*} [Fintype V] [DecidableEq V]

def seededReferenceUnreadEdges (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (i : ℕ) (x : Finset V→Bool) (Z : Finset (Finset V)) : Finset (Finset V) :=
  (seededReferenceState R roots gate x i).found.powersetCard 2 \
    (Z∪(seededReferenceTape R roots gate i x).2.toFinset.image Prod.fst)

theorem seeded_reference_unread_extra_charge
    (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (i T : ℕ) (x : Finset V→Bool) (Z : Finset (Finset V)) (A : (↥Z→Bool)→Prop)
    (hSize : (seededReferenceState R roots gate x i).found.card≤T)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    let D := seededReferenceUnreadEdges R roots gate i x Z
    let P := bitField (E:=Finset V) q hq hq1
    let S (y : Finset V→Bool) := seededReferenceTape R roots gate i y=seededReferenceTape R roots gate i x ∧
      A (fun e : ↥Z=>y e.val)
    eventProb P (fun y=>S y∧ ∃ e∈D,y e=true)≤(T:ℝ)^2*q*eventProb P S := by
  dsimp only
  let D := seededReferenceUnreadEdges R roots gate i x Z
  let P := bitField (E:=Finset V) q hq hq1
  let S (y : Finset V→Bool) := seededReferenceTape R roots gate i y=seededReferenceTape R roots gate i x ∧
    A (fun e : ↥Z=>y e.val)
  have hSingle (e : Finset V) (he : e∈D) :
      eventProb P (fun y=>S y∧y e=true)=q*eventProb P S := by
    apply reference_bit_independent_invariant_event e q hq hq1 S
    intro u v hUV
    have hE := (mem_sdiff.mp he).2
    have hZ : e∉Z := fun h=>hE (mem_union_left _ h)
    have hTr : e∉(seededReferenceTape R roots gate i x).2.toFinset.image Prod.fst := fun h=>hE (mem_union_right _ h)
    have hh (w w' : Finset V→Bool) (hw : ∀ j,j≠e→w j=w' j)
        (ht : seededReferenceTape R roots gate i w=seededReferenceTape R roots gate i x) :
        seededReferenceTape R roots gate i w'=seededReferenceTape R roots gate i x := by
      have h : seededReferenceTape R roots gate i x=seededReferenceTape R roots gate i w := ht.symm
      apply ((seededReferenceTape_fiber R roots gate i x w').mpr ?_).symm
      let F := seededReferenceFIFO R
      let s := seededReferenceStart roots
      let n := seededReferenceTime R roots gate x i
      have h0 : F.readTrace x n s=F.readTrace w n s := (seededReferenceTape_fiber R roots gate i x w).mp h
      symm
      apply (F.trace_fiber_iff x w' n s).mpr
      intro j b hj
      have hn : j≠e := by
        intro hje
        subst j
        apply hTr
        exact mem_image.mpr ⟨(e,b),List.mem_toFinset.mpr hj,rfl⟩
      exact (hw j hn).symm.trans ((F.trace_fiber_iff x w n s).mp h0.symm j b hj)
    have hA' : (fun j : ↥Z=>u j.val)=(fun j : ↥Z=>v j.val) := by
      funext j
      exact hUV j.val (fun h=>hZ (h ▸ j.prop))
    unfold S
    rw [hA']
    exact ⟨fun h=>⟨hh u v hUV h.1,h.2⟩,fun h=>⟨hh v u (fun j hj=>(hUV j hj).symm) h.1,h.2⟩⟩
  have hCard : D.card≤T^2 := by
    refine (card_le_card (sdiff_subset : D⊆(seededReferenceState R roots gate x i).found.powersetCard 2)).trans ?_
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hSize _)
  calc
    _ ≤ ∑ e∈D,eventProb P (fun y=>S y∧y e=true) := by
      apply le_trans (eventProb_mono P _ (fun y=>∃ e∈D,S y∧y e=true) ?_) (eventProb_union_le P D _)
      rintro y ⟨hy,e,he,hb⟩
      exact ⟨e,he,hy,hb⟩
    _ = (D.card:ℝ)*(q*eventProb P S) := by
      rw [sum_congr rfl hSingle]
      simp
    _ ≤ _ := by
      have hC : (D.card:ℝ)≤(T:ℝ)^2 := by exact_mod_cast hCard
      exact (mul_le_mul_of_nonneg_right hC (mul_nonneg hq (eventProb_nonneg _ _))).trans_eq (by ring)

#print axioms seeded_reference_unread_extra_charge
end
end JSP960.CriticalQuery.FixedSample
