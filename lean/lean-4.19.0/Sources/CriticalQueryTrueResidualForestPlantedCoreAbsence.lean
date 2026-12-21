module

public import CriticalQueryTrueResidualForestRelativeJanson
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] [DecidableEq X] [DecidableEq I]

def forestFreshSupport (K F : Finset X) : Finset {x // x∉K}:=
  univ.filter (fun x=>x.val∈F)

omit [DecidableEq I] in
theorem forest_planted_no_other_cores (K : Finset X) (S : Finset I) (F : I→Finset X)
    (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    eventProb (bitField q hp hq) (fun x=>allPresent K x∧avoids (fun i=>allPresent (F i)) S x)=
      q^K.card*eventProb (bitField (E:={x // x∉K}) q hp hq)
        (avoids (fun i=>allPresent (forestFreshSupport K (F i))) S) := by
  classical
  let A := fun x : K→Bool=>∀ z,x z=true
  let B := avoids (fun i=>allPresent (forestFreshSupport K (F i))) S
  let E := split (fun x : X=>x∈K)
  have he : (fun x=>allPresent K x∧avoids (fun i=>allPresent (F i)) S x) =
      (fun x : X→Bool=>A (E x).1∧B (E x).2) := by
    funext x
    apply propext
    have hA : allPresent K x↔A (E x).1 :=
      ⟨fun h z=>h z.val z.property,fun h z hz=>h ⟨z,hz⟩⟩
    have hB (h : allPresent K x) (i : I) :
        allPresent (F i) x ↔ allPresent (forestFreshSupport K (F i)) (E x).2 := by
      constructor
      · intro hi z hz
        exact hi z.val (mem_filter.mp hz).2
      · intro hi z hz
        by_cases H : z∈K
        · exact h z H
        · exact hi ⟨z,H⟩ (mem_filter.mpr ⟨mem_univ _,hz⟩)
    constructor
    · rintro ⟨h,hh⟩
      exact ⟨hA.mp h,fun i hi hx=>hh i hi ((hB h i).mpr hx)⟩
    · rintro ⟨h,hh⟩
      have h' := hA.mpr h
      exact ⟨h',fun i hi hx=>hh i hi ((hB h' i).mp hx)⟩
  rw [he]
  have hh := eventProb_bit_split K q hp hq A B
  dsimp only at hh
  rw [hh]
  congr 1
  rw [←eventProb_all_present K q hp hq]
  exact (eventProb_bit_restrict K q hp hq A).symm.trans (by
    congr 1
    funext x
    exact propext ⟨fun h z hz=>h ⟨z,hz⟩,fun h z=>h z.val z.property⟩)

#print axioms forest_planted_no_other_cores
end
end JSP960.CriticalQuery.FixedSample
