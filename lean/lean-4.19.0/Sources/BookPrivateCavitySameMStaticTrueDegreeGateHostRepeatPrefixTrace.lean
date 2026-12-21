module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualRepeatOrder
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMergedRecord
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPaidReindexedPrefix
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy

open Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw

noncomputable section
open scoped Classical

/-- The sorted records before the first repeated label are exactly the earlier chart births. -/
theorem degree_gate_repeat_prefix_record_mem
    (L : List Offer) (F : List ((ℕ×ℕ)×ℕ)) (q : Offer)
    (φ : ℕ → ℕ)
    (hRecord : ∀ (i : ℕ) (t : Offer), L[i]? = some t →
      ∃ z : (ℕ×ℕ)×ℕ, F[i]? = some z ∧ z.2 = φ t.c ∧
        ({canonicalEdge z.1.1 z.2,canonicalEdge z.1.2 z.2} : Finset Edge) =
          (degreeGateSpokes t).image (degreeGatePaintEdge φ)) :
    let R := degreeGateBirthAgeIndices L q.c
    let Z := degreeGateRepeatSchedule L.length (L.idxOf q) R
    let J := degreeGateReindexTrace F Z
    ∀ z, z ∈ J.take R.card ↔
      ∃ (i : ℕ) (t : Offer), L[i]? = some t ∧ t.c < q.c ∧ F[i]? = some z := by
  intro R Z J z
  have hTake : Z.take R.card = R.sort (· ≤ ·) := by
    change (R.sort (· ≤ ·) ++ _).take R.card = _
    rw [← Finset.length_sort (s:=R) (r:=(· ≤ ·)), List.take_left]
  change z ∈ (Z.map fun j => F[j]?.getD ((0,0),0)).take R.card ↔ _
  rw [← List.map_take,hTake]
  simp only [List.mem_map,Finset.mem_sort]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hiL : i < L.length := mem_range.mp (mem_filter.mp hi).1
    obtain ⟨w,hW,_,_⟩ := hRecord i L[i] (List.getElem?_eq_getElem hiL)
    exact ⟨i,L[i],List.getElem?_eq_getElem hiL,
      (degree_gate_birth_age_indexed L q.c i _ (List.getElem?_eq_getElem hiL)).mp hi,
      by rw [hW]; rfl⟩
  · rintro ⟨i,t,ht,ha,hz⟩
    exact ⟨i,(degree_gate_birth_age_indexed L q.c i t ht).mpr ha,by rw [hz]; rfl⟩

theorem degree_gate_repeat_prefix_record_geometry
    (L : List Offer) (F : List ((ℕ×ℕ)×ℕ)) (q : Offer) (φ : ℕ → ℕ)
    (hRecord : ∀ (i : ℕ) (t : Offer), L[i]? = some t →
      ∃ z : (ℕ×ℕ)×ℕ, F[i]? = some z ∧ z.2 = φ t.c ∧
        ({canonicalEdge z.1.1 z.2,canonicalEdge z.1.2 z.2} : Finset Edge) =
          (degreeGateSpokes t).image (degreeGatePaintEdge φ)) :
    let R := degreeGateBirthAgeIndices L q.c
    let Z := degreeGateRepeatSchedule L.length (L.idxOf q) R
    let J := degreeGateReindexTrace F Z
    let B := L.toFinset.filter (fun t => t.c < q.c)
    ((J.take R.card).map Prod.snd).toFinset = (B.image Offer.c).image φ ∧
    degreeGateRealTraceEdges (J.take R.card) =
      (B.biUnion degreeGateSpokes).image (degreeGatePaintEdge φ) := by
  intro R Z J B
  have hMem := degree_gate_repeat_prefix_record_mem L F q φ hRecord
  have hFind (t : Offer) (ht : t ∈ B) :
      ∃ (i : ℕ) (z : (ℕ×ℕ)×ℕ), F[i]? = some z ∧
        z ∈ J.take R.card ∧ z.2 = φ t.c ∧
        ({canonicalEdge z.1.1 z.2,canonicalEdge z.1.2 z.2} : Finset Edge) =
          (degreeGateSpokes t).image (degreeGatePaintEdge φ) := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp h₁)
    obtain ⟨z,hz,hz₂,hzE⟩ := hRecord i t hi
    exact ⟨i,z,hz,(hMem z).mpr ⟨i,t,hi,h₂,hz⟩,hz₂,hzE⟩
  have hLift (z : (ℕ×ℕ)×ℕ) (hz : z ∈ J.take R.card) :
      ∃ t ∈ B, z.2 = φ t.c ∧
        ({canonicalEdge z.1.1 z.2,canonicalEdge z.1.2 z.2} : Finset Edge) =
          (degreeGateSpokes t).image (degreeGatePaintEdge φ) := by
    obtain ⟨i,t,ht,ha,hz'⟩ := (hMem z).mp hz
    obtain ⟨w,hw,h₂,hE⟩ := hRecord i t ht
    have hEq := Option.some.inj (hz'.symm.trans hw)
    subst w
    exact ⟨t,mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨i,ht⟩),ha⟩,h₂,hE⟩
  constructor
  · ext x
    rw [List.mem_toFinset, List.mem_map, Finset.image_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht,hz,_⟩ := hLift z hz
      exact mem_image.mpr ⟨t,ht,hz.symm⟩
    · intro hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨_,z,_,hz,h₂,_⟩ := hFind t ht
      exact ⟨z,hz,h₂⟩
  · ext x
    simp only [degreeGateRealTraceEdges, Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨z,hz,hx⟩
      obtain ⟨t,ht,_,hE⟩ := hLift z hz
      rw [hE] at hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨e,mem_biUnion.mpr ⟨t,ht,he⟩,rfl⟩
    · intro hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨t,ht,he⟩ := mem_biUnion.mp he
      obtain ⟨_,z,_,hz,_,hE⟩ := hFind t ht
      exact ⟨z,hz,by rw [hE]; exact mem_image_of_mem _ he⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
