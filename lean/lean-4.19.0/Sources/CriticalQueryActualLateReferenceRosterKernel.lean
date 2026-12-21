module

public import CriticalQueryActualLateFiniteSpliceReadout
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section

theorem reference_bitfield_through_injective_coordinates
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : A↪B) (q : ℝ) (hq : 0≤q) (h1 : q≤1) (H : (A→Bool)→Prop) :
    eventProb (bitField (E:=B) q hq h1) (fun x=>H (x ∘ f))=
      eventProb (bitField (E:=A) q hq h1) H := by
  let S := (univ : Finset A).map f
  let g : A→↥S := fun i=>⟨f i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hg : Function.Bijective g := ⟨
    fun i j h=>f.injective (congrArg Subtype.val h),
    fun z=>by
      obtain ⟨i,_,hi⟩:=mem_map.mp z.prop
      exact ⟨i,Subtype.ext hi⟩⟩
  let e := Equiv.ofBijective g hg
  have hQ := eventProb_bit_restrict S q hq h1 (fun x=>H (x∘e))
  change eventProb (bitField (E:=B) q hq h1) (fun x=>H (x∘f))=
    eventProb (bitField (E:=↥S) q hq h1) (fun x=>H (x∘e)) at hQ
  exact hQ.trans (reference_bitfield_reindex e q hq h1 H)

def referencePullbackBits {I V : Type*} [DecidableEq I]
    (f : I↪V) (x : Finset V→Bool) : Finset I→Bool :=
  x ∘ (mapEmbedding f).toEmbedding

theorem reference_pullback_triangle_free
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (f : I↪V) (R : Finset I) (x : Finset V→Bool) :
    erTriangleFree (R.map f) x ↔ erTriangleFree R (referencePullbackBits f x) := by
  constructor
  · intro h t ht hp
    have ht' : t.map f∈triangleRoster (R.map f) := by
      unfold triangleRoster
      rw [powersetCard_map]
      exact mem_map.mpr ⟨t,ht,rfl⟩
    apply h _ ht'
    intro e he
    change e∈(t.map f).powersetCard 2 at he
    rw [powersetCard_map] at he
    obtain ⟨b,hb,rfl⟩:=mem_map.mp he
    exact hp b hb
  · intro h t ht hp
    change t∈(R.map f).powersetCard 3 at ht
    rw [powersetCard_map] at ht
    obtain ⟨b,hb,rfl⟩:=mem_map.mp ht
    apply h b hb
    intro e he
    apply hp (e.map f)
    change e.map f∈(b.map f).powersetCard 2
    rw [powersetCard_map]
    exact mem_map.mpr ⟨e,he,rfl⟩

theorem reference_pullback_roster_pairs
    {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (f : I↪V) (R : Finset I) (x : Finset V→Bool) :
    readEnumerationPairs f (literalInducedPairs (referenceRosterGraph (R.map f) x) (R.map f))=
      literalInducedPairs (referenceRosterGraph R (referencePullbackBits f x)) R := by
  ext z
  rcases z with ⟨a,b⟩
  have hMem (i : I) : f i∈R.map f↔i∈R := by simp
  have hPair : ({a,b} : Finset I).map f={f a,f b} := by simp
  have hne : f a≠f b↔a≠b := not_congr f.injective.eq_iff
  simp only [readEnumerationPairs,literalInducedPairs,mem_filter,mem_univ,true_and,
    Finset.mem_product,referenceRosterGraph,Prod.fst,Prod.snd,hMem,hne,referencePullbackBits,
    Function.comp_apply,mapEmbedding_apply,RelEmbedding.coe_toEmbedding,hPair]

theorem reference_roster_labelled_tf_common_events
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f : I↪V) (R : Finset I) (q : ℝ) (hq : 0≤q) (h1 : q≤1)
    (E : Finset (I×I)→Prop) :
    let p := bitField (E:=Finset V) q hq h1
    let a := bitField (E:=Finset I) q hq h1
    let Y (x : Finset V→Bool) := readEnumerationPairs f
      (literalInducedPairs (referenceRosterGraph (R.map f) x) (R.map f))
    let Z (x : Finset I→Bool) := literalInducedPairs (referenceRosterGraph R x) R
    eventProb p (fun x=>erTriangleFree (R.map f) x ∧ E (Y x))=
      eventProb a (fun x=>erTriangleFree R x ∧ E (Z x)) := by
  dsimp only
  simp_rw [reference_pullback_roster_pairs,reference_pullback_triangle_free]
  exact reference_bitfield_through_injective_coordinates (mapEmbedding f).toEmbedding q hq h1
    (fun x=>erTriangleFree R x ∧ E (literalInducedPairs (referenceRosterGraph R x) R))

theorem reference_roster_labelled_tf_common_conditional
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f : I↪V) (R : Finset I) (q : ℝ) (hq : 0≤q) (h1 : q≤1)
    (E : Finset (I×I)→Prop) :
    let p := bitField (E:=Finset V) q hq h1
    let a := bitField (E:=Finset I) q hq h1
    let Y (x : Finset V→Bool) := readEnumerationPairs f
      (literalInducedPairs (referenceRosterGraph (R.map f) x) (R.map f))
    let Z (x : Finset I→Bool) := literalInducedPairs (referenceRosterGraph R x) R
    eventProb p (fun x=>erTriangleFree (R.map f) x ∧ E (Y x))/eventProb p (erTriangleFree (R.map f))=
      eventProb a (fun x=>erTriangleFree R x ∧ E (Z x))/eventProb a (erTriangleFree R) := by
  dsimp only
  rw [reference_roster_labelled_tf_common_events f R q hq h1 E]
  have h := reference_roster_labelled_tf_common_events f R q hq h1 (fun _=>True)
  dsimp only at h
  simp only [and_true] at h
  rw [h]

#print axioms reference_roster_labelled_tf_common_conditional
end
end JSP960.CriticalQuery.FixedSample
