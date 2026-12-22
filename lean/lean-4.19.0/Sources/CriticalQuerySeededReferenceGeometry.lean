module

public import CriticalQuerySeededReferencePath
public import CriticalQueryReferenceFIFOClosure
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem seeded_reference_reached_closed (R : Finset V) (roots : List V)
    (gate : RefFIFOState V→Prop) (i : ℕ) (x : Finset V→Bool)
    (hE : (seededReferenceState R roots gate x i).queue=[])
    (hS : (seededReferenceState R roots gate x i).scan=none) :
    ∀ v∈(seededReferenceState R roots gate x i).found,
      ∀ u∈R\(seededReferenceState R roots gate x i).found,x {v,u}=false := by
  let s := seededReferenceStart roots
  let t := seededReferenceTime R roots gate x i
  have hInv : RefFIFOInventory s := by
    simp [s,seededReferenceStart,RefFIFOInventory]
  have hEdge : RefFIFOEdgeInvariant R x s := by
    simp [s,seededReferenceStart,RefFIFOEdgeInvariant]
  have he : seededReferenceState R roots gate x i=
      (referenceFIFO R [] (R.card+1)).run x t s :=
    reference_birth_run_eq R [] (R.card+1) t x s
  rw [he] at hE hS ⊢
  exact referenceFIFO_no_cross_after_empty_queue R [] (R.card+1) t x s hInv hEdge hE hS

def seededReachPath (x : Finset V→Bool) (R S : Finset V) (u : V) : Prop :=
  ∃ a∈S,∃ l : List V, l.head?=some a ∧ l.getLast?=some u ∧
    (∀ v∈l,v∈R) ∧ l.IsChain (fun v w=>v≠w ∧ x {v,w}=true)

theorem seeded_reach_step {x : Finset V→Bool} {R S : Finset V}
    {u v : V} (h : seededReachPath x R S u) (hv : v∈R) (hne : u≠v) (hb : x {u,v}=true) :
    seededReachPath x R S v := by
  obtain ⟨a,ha,l,hH,hL,hSub,hC⟩ := h
  have hn : l≠[] := by intro hh; simp [hh] at hL
  refine ⟨a,ha,l++[v],?_,by simp,?_,?_⟩
  · cases l <;> simp_all
  · intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · exact hSub j hj
    · have : j=v := by simpa using hj
      exact this ▸ hv
  · rw [List.isChain_append]
    refine ⟨hC,by simp,?_⟩
    simp [hL,hne,hb]

theorem seeded_reach_closed_contains {x : Finset V→Bool} {R S D : Finset V}
    (hS : S⊆D) (hC : ∀ u∈D,∀ v∈R\D,x {u,v}=false)
    {v : V} (h : seededReachPath x R S v) : v∈D := by
  obtain ⟨a,ha,L,hH,hL,hR,hCh⟩ := h
  have hh (l : List V) (u v : V) (hh₁ : l.head?=some u) (hh₂ : l.getLast?=some v)
      (hu : u∈D) (hR : ∀ z∈l,z∈R) (hc : l.IsChain (fun z w=>z≠w ∧ x {z,w}=true)) : v∈D := by
    induction l generalizing u v with
    | nil => simp at hh₁
    | cons b l ih =>
      have hbu : b=u := Option.some.inj hh₁
      subst b
      cases l with
      | nil =>
        have : u=v := by simpa using hh₂
        exact this ▸ hu
      | cons y ys =>
        have hcy := List.isChain_cons_cons.mp hc
        have hyR := hR y (by simp)
        have hyD : y∈D := by
          by_contra hy
          have hf := hC u hu y (mem_sdiff.mpr ⟨hyR,hy⟩)
          rw [hcy.1.2] at hf
          contradiction
        exact ih y v rfl (by simpa using hh₂) hyD (fun z hz=>hR z (by simp [hz])) hcy.2
  exact hh L a v hH hL (hS ha) hR hCh

theorem seeded_reference_reached_connected_to_seed (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ) :
    ∀ v∈(seededReferenceState R roots gate x i).found,seededReachPath x R roots.toFinset v := by
  induction i with
  | zero =>
    intro v hv
    change v∈roots.toFinset at hv
    exact ⟨v,hv,[v],rfl,rfl,by simpa using hRoots hv,by simp⟩
  | succ i ih =>
    let s := seededReferenceState R roots gate x i
    let t := seededReferenceState R roots gate x (i+1)
    have hs := seededReferenceState_clean R roots hRoots hND gate x i
    by_cases hOn : gate s ∧ s.queue≠[]
    · obtain ⟨v,Q,hQ⟩ := List.exists_cons_of_ne_nil hOn.2
      have hv : v∈s.found := by change v∈(seededReferenceState R roots gate x i).found; rw [hs.all,hQ]; simp
      have hV := hs.found hv
      have hTime : 1+(R.erase v).toList.length+1=R.card+1 := by
        rw [length_toList,card_erase_of_mem hV]
        have hp := card_pos.mpr ⟨v,hV⟩
        omega
      have hS : s=⟨s.found,v::Q,none,s.processed⟩ := by
        have h : s.scan=none := hs.scan
        rw [←hQ,←h]
      have hi := reference_row_finish_from_queue R [] (R.card+1) (Nat.lt_succ_self _)
        x s.found s.processed Q v hs.found hv
      dsimp only at hi
      rw [hTime,←hS] at hi
      have ht : t.found=s.found∪((R\s.found).filter (fun u=>x {v,u}=true)) := by
        unfold t
        rw [seededReferenceState_next,show seededReferenceAdvance R gate s=R.card+1 from ite_eq_left hOn]
        unfold seededReferenceFIFO
        rw [reference_birth_run_eq,hi]
        change _∪(referenceRowBirthList x v s.found (R.erase v).toList).toFinset=_
        rw [reference_row_ordinary_candidate R s.found x v hv]
      intro u hu
      change u∈t.found at hu
      rw [ht] at hu
      rcases mem_union.mp hu with hu|hu
      · exact ih u hu
      · obtain ⟨hu,hb⟩ := mem_filter.mp hu
        obtain ⟨hUR,hUD⟩ := mem_sdiff.mp hu
        exact seeded_reach_step (ih v hv) hUR (fun he=>hUD (he ▸ hv)) hb
    · have ht : t=s := by
        unfold t
        rw [seededReferenceState_next]
        exact congrArg (fun j=>(seededReferenceFIFO R).run x j s)
          (ite_eq_right hOn : seededReferenceAdvance R gate s=0)
      change ∀ v∈t.found,_
      rw [ht]
      exact ih

theorem seeded_reference_completed_footprint_orderless (R : Finset V) (roots roots' : List V)
    (hRows : roots.toFinset=roots'.toFinset) (hRoots : roots.toFinset⊆R)
    (hND : roots.Nodup) (hND' : roots'.Nodup) (gate gate' : RefFIFOState V→Prop)
    (i i' : ℕ) (x : Finset V→Bool)
    (h : (seededReferenceState R roots gate x i).queue=[])
    (h' : (seededReferenceState R roots' gate' x i').queue=[]) :
    (seededReferenceState R roots gate x i).found=(seededReferenceState R roots' gate' x i').found := by
  have hInitial (l : List V) (g : RefFIFOState V→Prop) (j : ℕ) :
      l.toFinset⊆(seededReferenceState R l g x j).found := by
    exact (seededReferenceFIFO R).discovered_mono x _ (seededReferenceStart l)
  have hs := seededReferenceState_clean R roots hRoots hND gate x i
  have hs' := seededReferenceState_clean R roots' (hRows ▸ hRoots) hND' gate' x i'
  have hClose := seeded_reference_reached_closed R roots gate i x h hs.scan
  have hClose' := seeded_reference_reached_closed R roots' gate' i' x h' hs'.scan
  ext u
  constructor
  · intro hu
    have hh := seeded_reference_reached_connected_to_seed R roots hRoots hND gate x i u hu
    rw [hRows] at hh
    exact seeded_reach_closed_contains (hInitial roots' gate' i') hClose' hh
  · intro hu
    have hh := seeded_reference_reached_connected_to_seed R roots' (hRows ▸ hRoots) hND' gate' x i' u hu
    rw [←hRows] at hh
    exact seeded_reach_closed_contains (hInitial roots gate i) hClose hh

#print axioms seeded_reference_completed_footprint_orderless
end
end JSP960.CriticalQuery.FixedSample
