module

public import CriticalQuerySeededReferencePositive
public import CriticalQuerySeededReferenceUnread
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def seededReferenceNewborn (R : Finset V) (x : Finset V→Bool) (s : RefFIFOState V) (v : V) : List V :=
  referenceRowBirthList x v s.found (R.erase v).toList

def seededReferenceParentSet (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) : ℕ→Finset (Finset V)
  | 0 => ∅
  | i+1 =>
    let s := seededReferenceState R roots gate x i
    seededReferenceParentSet R roots gate x i ∪
      (if gate s then match s.queue with
        | []=>∅
        | v::_ => (seededReferenceNewborn R x s v).toFinset.image (fun u=>{v,u})
      else ∅)

theorem seeded_reference_positive_exact_parent (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ) (e : Finset V) :
    (e,true)∈(seededReferenceTape R roots gate i x).2↔e∈seededReferenceParentSet R roots gate x i := by
  induction i with
  | zero => simp [seededReferenceTape,seededReferenceTime,seededReferenceParentSet,AnchoredExposure.readTrace]
  | succ i ih =>
    let s := seededReferenceState R roots gate x i
    let F := seededReferenceFIFO R
    let n := seededReferenceTime R roots gate x i
    have h := seededReferenceState_clean R roots hRoots hND gate x i
    have hT : (seededReferenceTape R roots gate (i+1) x).2=
        (seededReferenceTape R roots gate i x).2++F.readTrace x (seededReferenceAdvance R gate s) s :=
      reference_trace_append_runs F x (seededReferenceStart roots) n (seededReferenceAdvance R gate s)
    rw [hT,List.mem_append,ih,seededReferenceParentSet,mem_union]
    change (_∨(e,true)∈F.readTrace x (seededReferenceAdvance R gate s) s)↔
      (_∨e∈(if gate s then match s.queue with | []=>∅ | v::_ => _ else ∅))
    by_cases hG : gate s
    · rw [ite_eq_left hG]
      cases hQ : s.queue with
      | nil => simp [seededReferenceAdvance,hQ,AnchoredExposure.readTrace]
      | cons v Q =>
        have hv : v∈s.found := by
          change v∈(seededReferenceState R roots gate x i).found
          rw [h.all,hQ]
          simp
        have hA : seededReferenceAdvance R gate s=R.card+1 :=
          ite_eq_left ⟨hG,by simp [hQ]⟩
        rw [hA,seeded_reference_whole_row_positive R x s h v Q hQ e]
        suffices he : (∃ u∈R\s.found,x {v,u}=true ∧ e={v,u}) ↔
            e∈(seededReferenceNewborn R x s v).toFinset.image (fun u=>({v,u}:Finset V)) from or_congr Iff.rfl he
        unfold seededReferenceNewborn
        rw [reference_row_ordinary_candidate R s.found x v hv]
        constructor
        · rintro ⟨u,hu,hb,he⟩
          exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hb⟩,he.symm⟩
        · intro hU
          obtain ⟨u,hu,he⟩ := mem_image.mp hU
          exact ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,he.symm⟩

    · rw [ite_eq_right hG]
      have hA : seededReferenceAdvance R gate s=0 := ite_eq_right (fun h=>hG h.1)
      simp [hA,AnchoredExposure.readTrace]

def seededReferenceInducedEdges (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (i : ℕ) (x : Finset V→Bool) : Finset (Finset V) :=
  ((seededReferenceState R roots gate x i).found.powersetCard 2).filter (fun e=>x e=true)

theorem seeded_reference_induced_edges_certified (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (gate : RefFIFOState V→Prop)
    (i : ℕ) (x : Finset V→Bool) (Z : Finset (Finset V))
    (hNo : ∀ e∈seededReferenceUnreadEdges R roots gate i x Z,x e=false) :
    seededReferenceInducedEdges R roots gate i x⊆Z∪seededReferenceParentSet R roots gate x i := by
  intro e he
  obtain ⟨heD,hb⟩ := mem_filter.mp he
  by_cases hz : e∈Z
  · exact mem_union_left _ hz
  · have ht : e∈(seededReferenceTape R roots gate i x).2.toFinset.image Prod.fst := by
      by_contra ht
      have hu : e∈seededReferenceUnreadEdges R roots gate i x Z :=
        mem_sdiff.mpr ⟨heD,fun h=>(mem_union.mp h).elim hz ht⟩
      rw [hNo e hu] at hb
      contradiction
    obtain ⟨⟨j,b⟩,hm,heq⟩ := mem_image.mp ht
    change j=e at heq
    subst j
    have hM : (e,b)∈(seededReferenceTape R roots gate i x).2 := List.mem_toFinset.mp hm
    have hX : x e=b := (seededReferenceFIFO R).trace_sound x _ (seededReferenceStart roots) e b hM
    have hB : b=true := hX.symm.trans hb
    rw [hB] at hM
    exact mem_union_right _ ((seeded_reference_positive_exact_parent R roots hRoots hND gate x i e).mp hM)

#print axioms seeded_reference_positive_exact_parent
#print axioms seeded_reference_induced_edges_certified
end
end JSP960.CriticalQuery.FixedSample
