module

public import CriticalQueryReferenceBirthSlotGeometry
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All physical marked positions can be recovered from one complete
birth-only trace, but the bits at those positions were never read
by that trace. Hence, **jointly** given the whole count calendar,
there is one independent Bernoulli field on those exact slots. -/
theorem reference_birth_calendar_unread_iid
    {I : Type*} [Fintype I] [DecidableEq I]
    (R : Finset V) (roots : List V) (cap n : ℕ)
    (mark : List (Finset V×Bool)→I→Finset V)
    (calendar : List (Finset V×Bool)→Prop)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) (E : (I→Bool)→Prop)
    (hMark : let A := referenceBirthOnlyFIFO R roots cap
      ∀ x,let tr := A.readTrace x n refFIFOStart
        calendar tr → Function.Injective (mark tr) ∧
          ∀ i b,(mark tr i,b)∉tr) :
    let A := referenceBirthOnlyFIFO R roots cap
    let p := bitField (E:=Finset V) q hq.le hq1.le
    let τ := fun x=>A.readTrace x n refFIFOStart
    eventProb p (fun x=>calendar (τ x) ∧ E (x∘mark (τ x)))=
      eventProb (bitField (E:=I) q hq.le hq1.le) E * eventProb p (fun x=>calendar (τ x)) := by
  classical
  let A := referenceBirthOnlyFIFO R roots cap
  let τ := fun x=>A.readTrace x n refFIFOStart
  let p := bitField (E:=Finset V) q hq.le hq1.le
  let c := eventProb (bitField (E:=I) q hq.le hq1.le) E
  change eventProb p (fun x=>calendar (τ x)∧E (x∘mark (τ x)))=c*eventProb p (fun x=>calendar (τ x))
  apply reference_trace_coarsen_constant p τ calendar (fun x=>E (x∘mark (τ x))) c
  intro x hx
  obtain ⟨hi,hu⟩:=hMark x hx
  let marked := mark (τ x)
  let P := (univ : Finset (Finset V))\univ.image marked
  have hall : ∀ e b,(e,b)∈A.readTrace x n refFIFOStart→e∈P := by
    intro e b hb
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro he
    obtain ⟨j,_,rfl⟩:=mem_image.mp he
    exact hu j b hb
  let a (i : I) : {e // e∉P} := ⟨marked i,fun h=>(mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))⟩
  let iso : I≃{e // e∉P} := Equiv.ofBijective a ⟨fun i j h=>hi (congrArg Subtype.val h),fun b=>by
    have hb : b.val∈univ.image marked := by
      by_contra h
      exact b.prop (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    obtain ⟨i,_,he⟩:=mem_image.mp hb
    exact ⟨i,Subtype.ext he⟩⟩
  let D := fun b : {e // e∉P}→Bool=>E (b∘iso)
  have hP : 0<eventProb p (fun y=>τ y=τ x) :=
    eventProb_of_positive_atom p _ x rfl (er_bit_atom_positive hq hq1 x)
  have h1 := reference_trace_remainder_conditional A x refFIFOStart n P hall q hq.le hq1.le D hP
  have h2 := reference_bitfield_reindex iso q hq.le hq1.le E
  have he : (fun y=>τ y=τ x∧E (y∘mark (τ y)))=(fun y=>τ y=τ x∧E (y∘marked)) := by
    funext y
    by_cases h : τ y=τ x <;> simp [h,marked]
  rw [he]
  exact (div_eq_iff hP.ne').mp (h1.trans h2)

#print axioms reference_birth_calendar_unread_iid
end
end JSP960.CriticalQuery.FixedSample

