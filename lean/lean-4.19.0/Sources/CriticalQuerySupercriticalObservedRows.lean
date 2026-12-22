module

public import CriticalQuerySeededReferenceUnreadGlobal
public import CriticalQuerySupercriticalWarningLocal
@[expose] public section

/-! Literal row reconstruction of the seeded birth-only prefix.  Extra
unread bits are the sole possible loss, even before the queue empties. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeSeededObservedBits (R : Finset V) (roots : List V)
    (g : RefFIFOState V→Prop) (i : ℕ) (x : Finset V→Bool) (Z : Finset (Finset V))
    (e : Finset V) : Bool :=
  decide ((e,true)∈(seededReferenceTape R roots g i x).2 ∨ e∈Z ∧ x e=true)

omit [Fintype V] in
theorem native_seeded_observed_bits_le
    (R : Finset V) (roots : List V) (g : RefFIFOState V→Prop) (i : ℕ)
    (x : Finset V→Bool) (Z : Finset (Finset V)) (e : Finset V)
    (ht : nativeSeededObservedBits R roots g i x Z e=true) : x e=true := by
  have h : (e,true)∈(seededReferenceTape R roots g i x).2 ∨ e∈Z ∧ x e=true :=
    of_decide_eq_true ht
  rcases h with h|h
  · let A := seededReferenceFIFO R
    let s := seededReferenceStart roots
    let n := seededReferenceTime R roots g x i
    exact (A.trace_fiber_iff x x n s).mp rfl e true h
  · exact h.2

omit [Fintype V] in
theorem native_seeded_processed_forward
    (R : Finset V) (roots : List V) (g : RefFIFOState V→Prop)
    (i : ℕ) (x : Finset V→Bool) (v u : V)
    (hv : v∈(seededReferenceState R roots g x i).processed)
    (hu : u∈R) (hne : v≠u) (hb : x {v,u}=true) :
    u∈(seededReferenceState R roots g x i).found := by
  let s := seededReferenceStart roots
  let t := seededReferenceTime R roots g x i
  have he : seededReferenceState R roots g x i=
      (referenceFIFO R [] (R.card+1)).run x t s :=
    reference_birth_run_eq R [] (R.card+1) t x s
  rw [he] at hv ⊢
  exact (referenceFIFO_run_edgeInvariant R [] (R.card+1) t x s
    (by simp [s,seededReferenceStart,RefFIFOInventory])
    (by simp [s,seededReferenceStart,RefFIFOEdgeInvariant])).1 v hv u hu hne.symm hb

omit [Fintype V] in
theorem native_seeded_observed_processed_rows
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (g : RefFIFOState V→Prop) (i : ℕ) (x : Finset V→Bool) (Z : Finset (Finset V))
    (hClean : ∀ e∈seededReferenceUnreadEdges R roots g i x Z,x e=false)
    (v : V) (hv : v∈(seededReferenceState R roots g x i).processed) (u : V) :
    (referenceRosterGraph R x).Adj v u ↔
      (referenceRosterGraph R (nativeSeededObservedBits R roots g i x Z)).Adj v u := by
  constructor
  · rintro ⟨hvR,huR,hne,hb⟩
    refine ⟨hvR,huR,hne,?_⟩
    let e : Finset V := {v,u}
    have huf := native_seeded_processed_forward R roots g i x v u hv huR hne hb
    have hvf := (seededReferenceState_clean R roots hRoots hND g x i).procSub hv
    have hAll : e∈(seededReferenceState R roots g x i).found.powersetCard 2 := by
      apply mem_powersetCard.mpr
      refine ⟨?_,by simp [e,hne]⟩
      intro w hw
      rcases mem_insert.mp hw with he|he
      · rwa [he]
      · have he' := mem_singleton.mp he
        rwa [he']
    have hSeen : e∈Z∪(seededReferenceTape R roots g i x).2.toFinset.image Prod.fst := by
      by_contra hn
      exact Bool.false_ne_true ((hClean e (mem_sdiff.mpr ⟨hAll,hn⟩)).symm.trans hb)
    change nativeSeededObservedBits R roots g i x Z e=true
    apply decide_eq_true
    rcases mem_union.mp hSeen with hZ|hTr
    · exact Or.inr ⟨hZ,hb⟩
    · obtain ⟨⟨j,b⟩,hj,he⟩ := mem_image.mp hTr
      change j=e at he
      let A := seededReferenceFIFO R
      let s := seededReferenceStart roots
      let n := seededReferenceTime R roots g x i
      have hj' : (j,b)∈A.readTrace x n s := List.mem_toFinset.mp hj
      have hm := (A.trace_fiber_iff x x n s).mp rfl j b hj'
      have hb' : b=true := hm.symm.trans (he.symm ▸ hb)
      exact Or.inl (by simpa only [he,hb'] using! hj')
  · rintro ⟨hvR,huR,hne,hb⟩
    exact ⟨hvR,huR,hne,native_seeded_observed_bits_le R roots g i x Z {v,u} hb⟩

#print axioms native_seeded_observed_processed_rows
end
end JSP960.CriticalQuery.FixedSample

