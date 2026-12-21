module

public import CriticalQuerySupercriticalOneRoundVariance
public import CriticalQuerySupercriticalMaskedStarMass
@[expose] public section

/-! Finite vertex/edge marginal means after one parallel degree filter.
For an edge forced present, the two remaining stars are disjoint. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeDegreeFilterStar (S : Finset (Finset V)) (v : V) : Finset ↥S :=
  univ.filter (fun e=>v∈e.val)

omit [Fintype V] in
theorem native_degree_filter_incident_count (S : Finset (Finset V)) (w : ↥S→Bool) (a : V) :
    (nativeDegreeFilterIncident (nativeDegreeFilterSampleEdges S w) a).card=
      nativeMaskedBitCount (nativeDegreeFilterStar S a) w := by
  unfold nativeDegreeFilterIncident nativeDegreeFilterSampleEdges nativeDegreeFilterStar nativeMaskedBitCount
  rw [←card_map (f:=Function.Embedding.subtype (fun e=>e∈S))]
  congr 1
  ext e
  constructor
  · intro h
    obtain ⟨hm,ha⟩ := mem_filter.mp h
    obtain ⟨w',hw',rfl⟩ := mem_map.mp hm
    exact mem_map.mpr ⟨w',mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,(mem_filter.mp hw').2⟩,rfl⟩
  · intro h
    obtain ⟨w',hw',rfl⟩ := mem_map.mp h
    obtain ⟨ha,hw⟩ := mem_filter.mp hw'
    exact mem_filter.mpr ⟨mem_map.mpr ⟨w',mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩,(mem_filter.mp ha).2⟩

theorem native_one_round_vertex_probability (S : Finset (Finset V)) (a : V) (d : ℕ)
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    eventProb (bitField (E:=↥S) q hq h1)
      (fun w=>a∈nativeDegreeFilterVertices (nativeDegreeFilterSampleEdges S w) d)=
      nativeBinomialTail (nativeDegreeFilterStar S a).card d q := by
  have h : (fun w=>a∈nativeDegreeFilterVertices (nativeDegreeFilterSampleEdges S w) d)=
      (fun w=>d≤nativeMaskedBitCount (nativeDegreeFilterStar S a) w) := by
    funext w
    apply propext
    simp only [nativeDegreeFilterVertices,mem_filter,mem_univ,true_and,native_degree_filter_incident_count]
  rw [h,native_bitfield_mask_count_exact]

omit [Fintype V] in
theorem native_mask_count_erase_present {X : Type*} [DecidableEq X] (S : Finset X)
    (w : X→Bool) (e : X) (he : e∈S) (hw : w e=true) :
    nativeMaskedBitCount S w = nativeMaskedBitCount (S.erase e) w+1 := by
  unfold nativeMaskedBitCount
  have h : (S.erase e).filter (fun e=>w e=true)=(S.filter (fun e=>w e=true)).erase e := by
    ext i
    simp [and_assoc,and_left_comm]
  rw [h,card_erase_add_one (mem_filter.mpr ⟨he,hw⟩)]

omit [Fintype V] in
theorem native_remaining_degree_stars_disjoint
    (S : Finset (Finset V)) (j : ↥S) (a b : V) (hab : a≠b)
    (hj : j.val={a,b}) (hS : ∀ e∈S,e.card=2) :
    Disjoint ((nativeDegreeFilterStar S a).erase j) ((nativeDegreeFilterStar S b).erase j) := by
  apply Finset.disjoint_left.mpr
  intro k ha hb
  have hA : a∈k.val := (mem_filter.mp (mem_erase.mp ha).2).2
  have hB : b∈k.val := (mem_filter.mp (mem_erase.mp hb).2).2
  have hSub : ({a,b}:Finset V)⊆k.val := by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨hA,hB⟩
  have hEq : ({a,b}:Finset V)=k.val := eq_of_subset_of_card_le hSub (by
    rw [hS _ k.property,Finset.card_pair hab])
  exact (mem_erase.mp ha).1 (Subtype.ext (hEq.symm.trans hj.symm))

set_option maxHeartbeats 2100000 in
theorem native_one_round_edge_probability
    (S : Finset (Finset V)) (j : ↥S) (a b : V) (hab : a≠b)
    (hj : j.val={a,b}) (hS : ∀ e∈S,e.card=2) (d : ℕ)
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    eventProb (bitField (E:=↥S) q hq h1)
      (fun w=>j.val∈nativeDegreeFilterEdges (nativeDegreeFilterSampleEdges S w) d)=
      q*nativeBinomialTail ((nativeDegreeFilterStar S a).card-1) (d-1) q*
        nativeBinomialTail ((nativeDegreeFilterStar S b).card-1) (d-1) q := by
  let A := nativeDegreeFilterStar S a
  let B := nativeDegreeFilterStar S b
  have hA : j∈A := by simp [A,nativeDegreeFilterStar,hj]
  have hB : j∈B := by simp [B,nativeDegreeFilterStar,hj]
  have hInd := native_bitfield_two_remaining_stars (A.erase j) (B.erase j) j
    (native_remaining_degree_stars_disjoint S j a b hab hj hS)
    (not_mem_erase _ _) (not_mem_erase _ _) (d-1) q hq h1
  have hMask (w : ↥S→Bool) : j.val∈nativeDegreeFilterSampleEdges S w ↔ w j=true := by
    unfold nativeDegreeFilterSampleEdges
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := mem_map.mp h
      have hi' : i=j := Subtype.ext he
      simpa only [hi'] using (mem_filter.mp hi).2
    · intro h
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hFn : (fun w=>j.val∈nativeDegreeFilterEdges (nativeDegreeFilterSampleEdges S w) d)=
      (fun w=>w j=true ∧ d-1≤nativeMaskedBitCount (A.erase j) w ∧
        d-1≤nativeMaskedBitCount (B.erase j) w) := by
    funext w
    apply propext
    simp only [nativeDegreeFilterEdges,mem_filter,hMask]
    rw [show (j.val⊆nativeDegreeFilterVertices (nativeDegreeFilterSampleEdges S w) d)↔
      d≤nativeMaskedBitCount A w ∧ d≤nativeMaskedBitCount B w by
        rw [hj,insert_subset_iff,singleton_subset_iff]
        simp [nativeDegreeFilterVertices,native_degree_filter_incident_count,A,B]]
    constructor
    · rintro ⟨hw,ha,hb⟩
      rw [native_mask_count_erase_present A w j hA hw] at ha
      rw [native_mask_count_erase_present B w j hB hw] at hb
      exact ⟨hw,by omega,by omega⟩
    · rintro ⟨hw,ha,hb⟩
      rw [native_mask_count_erase_present A w j hA hw,native_mask_count_erase_present B w j hB hw]
      exact ⟨hw,by omega,by omega⟩
  rw [hFn,hInd,card_erase_of_mem hA,card_erase_of_mem hB]

#print axioms native_one_round_edge_probability
end
end JSP960.CriticalQuery.FixedSample

