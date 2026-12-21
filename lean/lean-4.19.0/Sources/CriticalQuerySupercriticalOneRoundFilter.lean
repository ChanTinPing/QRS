module

public import CriticalQuerySupercriticalReferenceAtoms
@[expose] public section

/-! Literal one-round degree filter and bounded differences. All edge
addresses are unordered two-subsets. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeDegreeFilterIncident (F : Finset (Finset V)) (u : V) : Finset (Finset V) :=
  F.filter (fun f=>u∈f)

def nativeDegreeFilterVertices (F : Finset (Finset V)) (d : ℕ) : Finset V :=
  univ.filter (fun u=>d≤(nativeDegreeFilterIncident F u).card)

def nativeDegreeFilterEdges (F : Finset (Finset V)) (d : ℕ) : Finset (Finset V) :=
  F.filter (fun e=>e⊆nativeDegreeFilterVertices F d)

theorem native_degree_filter_vertices_mono {F H : Finset (Finset V)} (h : F⊆H) (d : ℕ) :
    nativeDegreeFilterVertices F d⊆nativeDegreeFilterVertices H d := by
  intro u hu
  have hI : nativeDegreeFilterIncident F u⊆nativeDegreeFilterIncident H u :=
    filter_subset_filter _ h
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans (card_le_card hI)⟩

theorem native_degree_filter_edges_mono {F H : Finset (Finset V)} (h : F⊆H) (d : ℕ) :
    nativeDegreeFilterEdges F d⊆nativeDegreeFilterEdges H d := fun _f hf=>
  mem_filter.mpr ⟨h (mem_filter.mp hf).1,
    Subset.trans (mem_filter.mp hf).2 (native_degree_filter_vertices_mono h d)⟩

theorem native_degree_filter_new_vertices_subset (F : Finset (Finset V)) (e : Finset V) (d : ℕ) :
    nativeDegreeFilterVertices (insert e F) d \ nativeDegreeFilterVertices F d⊆e := by
  intro u hu
  by_contra he
  have hI : nativeDegreeFilterIncident (insert e F) u=nativeDegreeFilterIncident F u := by
    ext f
    simp only [nativeDegreeFilterIncident,mem_filter,mem_insert]
    constructor
    · rintro ⟨hf,huf⟩
      exact ⟨hf.elim (fun hh=>False.elim (he (hh ▸ huf))) (fun x=>x),huf⟩
    · tauto
  have hU := (mem_filter.mp (mem_sdiff.mp hu).1).2
  change d≤(nativeDegreeFilterIncident (insert e F) u).card at hU
  rw [hI] at hU
  exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,hU⟩)

theorem native_degree_filter_one_round_influence (F : Finset (Finset V)) (e : Finset V)
    (he : e.card=2) (d : ℕ) :
    (nativeDegreeFilterVertices (insert e F) d \ nativeDegreeFilterVertices F d).card≤2 ∧
    (nativeDegreeFilterEdges (insert e F) d \ nativeDegreeFilterEdges F d).card≤1+2*(d-1) := by
  let U := nativeDegreeFilterVertices F d
  let W := nativeDegreeFilterVertices (insert e F) d
  let D := W\U
  have hD : D.card≤2 := (card_le_card (native_degree_filter_new_vertices_subset F e d)).trans_eq he
  refine ⟨hD,?_⟩
  have hS : nativeDegreeFilterEdges (insert e F) d \ nativeDegreeFilterEdges F d⊆
      insert e (D.biUnion (nativeDegreeFilterIncident F)) := by
    intro f hf
    have hh := mem_sdiff.mp hf
    have hy := mem_filter.mp hh.1
    rcases mem_insert.mp hy.1 with hE | hF
    · exact mem_insert.mpr (Or.inl hE)
    · have hN : ¬f⊆U := fun hSub=>hh.2 (mem_filter.mpr ⟨hF,hSub⟩)
      obtain ⟨u,hu,huN⟩ := not_subset.mp hN
      have hU : u∈D := mem_sdiff.mpr ⟨hy.2 hu,huN⟩
      exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨u,hU,mem_filter.mpr ⟨hF,hu⟩⟩))
  have hI (u : V) (hu : u∈D) : (nativeDegreeFilterIncident F u).card≤d-1 := by
    have hh : ¬d≤(nativeDegreeFilterIncident F u).card := by
      intro h
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  calc
    _ ≤ (insert e (D.biUnion (nativeDegreeFilterIncident F))).card := card_le_card hS
    _ ≤ (D.biUnion (nativeDegreeFilterIncident F)).card+1 := card_insert_le _ _
    _ ≤ (∑ u∈D,(nativeDegreeFilterIncident F u).card)+1 := add_le_add_right card_biUnion_le _
    _ ≤ (D.card*(d-1))+1 := by
      apply add_le_add_right _ _
      simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (fun u hu=>hI u hu))
    _ ≤ _ := by
      rw [Nat.add_comm]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hD) _

#print axioms native_degree_filter_one_round_influence
end
end JSP960.CriticalQuery.FixedSample

