module

public import CriticalQueryActualLateReferenceDiscard
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem restricted_bit_field_exact (S : Finset A) (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    mapLaw (bitField (E:=A) q hq hq1) (fun w (i : ↥S)=>w i.val)=bitField (E:=↥S) q hq hq1 := by
  classical
  let P := bitField (E:=A) q hq hq1
  let Q := bitField (E:=↥S) q hq hq1
  apply eqLaw_of_mass
  funext z
  let e := fun w : ↥S→Bool=>w=z
  have hh := eventProb_bit_restrict S q hq hq1 e
  have h1 : (mapLaw P (fun w (i : ↥S)=>w i.val)).mass z=eventProb P (fun w=>e (fun i=>w i.val)) := by
    unfold mapLaw pushMass eventProb
    apply sum_congr rfl
    intro w _
    by_cases h : (fun i : ↥S=>w i.val)=z <;> simp [e,h]
  have h2 : eventProb Q e=Q.mass z := by
    unfold eventProb e
    rw [sum_eq_single z]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  exact h1.trans (hh.trans h2)

theorem iid_mark_set_restriction_exact (S : Finset A) (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    mapLaw (iidExactMarkSet (A:=A) q hq hq1) (fun h=>h.filter (fun e=>e∈S))=
      mapLaw (iidExactMarkSet (A:=↥S) q hq hq1)
        (fun h=>h.map (Function.Embedding.subtype (fun e=>e∈S))) := by
  classical
  let E : ↥S↪A := Function.Embedding.subtype (fun e=>e∈S)
  let g := fun (w : A→Bool)=>(univ : Finset A).filter (fun i=>w i=true)
  let f := fun (w : ↥S→Bool)=>(univ : Finset ↥S).filter (fun i=>w i=true)
  change mapLaw (mapLaw (bitField (E:=A) q hq hq1) g) (fun h=>h.filter (fun e=>e∈S))=
    mapLaw (mapLaw (bitField (E:=↥S) q hq hq1) f) (fun h=>h.map E)
  rw [←restricted_bit_field_exact S q hq hq1,map_comp_law,map_comp_law,map_comp_law]
  congr 1
  funext w
  ext e
  simp only [Function.comp_apply,g,mem_filter,mem_univ,true_and,mem_map,f]
  constructor
  · rintro ⟨hw,hs⟩
    exact ⟨⟨e,hs⟩,hw,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,i.property⟩

#print axioms iid_mark_set_restriction_exact
end
end JSP960.CriticalQuery.FixedSample

