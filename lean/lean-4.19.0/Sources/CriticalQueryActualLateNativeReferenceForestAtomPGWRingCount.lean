module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWRing
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

theorem native_pgw_nat_cycle_succ (l j : ℕ) (hj : j<l) :
    (j+1)%l = if j+1=l then 0 else j+1 := by
  split
  · rename_i h
    rw [h,Nat.mod_self]
  · apply Nat.mod_eq_of_lt
    omega

theorem native_pgw_ring_ordered (o l x y : ℕ) (hl : 3≤l) (hxy : x<y) :
    (x,y)∈nativePGWRingBlock o l → y=x+1 ∨ (x=o∧y+1=o+l) := by
  intro h
  obtain ⟨j,hj,h|h⟩ := (native_pgw_ring_block_mem o l x y).mp h
  · rw [native_pgw_nat_cycle_succ l j hj] at h
    split at h <;> omega
  · rw [native_pgw_nat_cycle_succ l j hj] at h
    split at h <;> omega

theorem native_pgw_ring_pairs_well_formed (o l : ℕ) (hl : 3≤l) :
    nativePairsWellFormed (nativePGWRingBlock o l) := by
  intro x y h
  have hn : x≠y := by
    obtain ⟨j,hj,h|h⟩ := (native_pgw_ring_block_mem o l x y).mp h <;>
      rw [native_pgw_nat_cycle_succ l j hj] at h <;> (split at h <;> omega)
  refine ⟨hn,?_⟩
  obtain ⟨j,hj,h|h⟩ := (native_pgw_ring_block_mem o l x y).mp h
  · exact (native_pgw_ring_block_mem o l y x).mpr ⟨j,hj,Or.inr h⟩
  · exact (native_pgw_ring_block_mem o l y x).mpr ⟨j,hj,Or.inl h⟩

theorem native_pgw_ring_exact_card (o l : ℕ) (hl : 3≤l) :
    (nativePGWRingBlock o l).card=2*l := by
  let f (j : ℕ) := (o+j,o+(j+1)%l)
  let g (j : ℕ) := (o+(j+1)%l,o+j)
  have hf : Function.Injective f := fun a b h=>Nat.add_left_cancel (congrArg Prod.fst h)
  have hg : Function.Injective g := fun a b h=>Nat.add_left_cancel (congrArg Prod.snd h)
  have hE : nativePGWRingBlock o l = (range l).image f∪(range l).image g := by
    ext ⟨x,y⟩
    rw [native_pgw_ring_block_mem,mem_union]
    simp only [mem_image,mem_range,Prod.mk.injEq,f,g]
    constructor
    · rintro ⟨j,hj,h|h⟩
      · exact Or.inl ⟨j,hj,h.1.symm,h.2.symm⟩
      · exact Or.inr ⟨j,hj,h.2.symm,h.1.symm⟩
    · rintro (⟨j,hj,h1,h2⟩|⟨j,hj,h1,h2⟩)
      · exact ⟨j,hj,Or.inl ⟨h1.symm,h2.symm⟩⟩
      · exact ⟨j,hj,Or.inr ⟨h2.symm,h1.symm⟩⟩
  have hDis : Disjoint ((range l).image f) ((range l).image g) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,he⟩ := mem_image.mp hq
    have h1 : o+(b+1)%l=o+a := congrArg Prod.fst he
    have h2 : o+b=o+(a+1)%l := congrArg Prod.snd he
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    rw [native_pgw_nat_cycle_succ l b hb'] at h1
    rw [native_pgw_nat_cycle_succ l a ha'] at h2
    split at h1 <;> split at h2 <;> omega
  rw [hE,card_union_of_disjoint hDis,card_image_of_injective _ hf,card_image_of_injective _ hg,card_range]
  omega

theorem native_pgw_seed_pairs_clean (o : ℕ) (ls : List ℕ)
    (hls : ∀ l∈ls,3≤l) :
    nativePairsWellFormed (nativeCyclicCanonicalSeedPairs o ls) ∧
    (nativeCyclicCanonicalSeedPairs o ls).card=2*ls.sum := by
  induction ls generalizing o with
  | nil => simp [nativePairsWellFormed,nativeCyclicCanonicalSeedPairs]
  | cons l ls ih =>
    have hl := hls l (by simp)
    obtain ⟨hTail,hCard⟩ := ih (o+l) (fun x hx=>hls x (by simp [hx]))
    have hRing := native_pgw_ring_pairs_well_formed o l hl
    change nativePairsWellFormed (nativePGWRingBlock o l∪nativeCyclicCanonicalSeedPairs (o+l) ls) ∧
      (nativePGWRingBlock o l∪nativeCyclicCanonicalSeedPairs (o+l) ls).card=2*(l+ls.sum)
    refine ⟨?_,?_⟩
    · intro a b h
      rcases mem_union.mp h with h|h
      · exact ⟨(hRing a b h).1,mem_union_left _ (hRing a b h).2⟩
      · exact ⟨(hTail a b h).1,mem_union_right _ (hTail a b h).2⟩
    · have hDis : Disjoint (nativePGWRingBlock o l) (nativeCyclicCanonicalSeedPairs (o+l) ls) := by
        apply disjoint_left.mpr
        rintro ⟨a,b⟩ ha hb
        have hA := native_pgw_ring_endpoints o l a b ha
        have hB := native_pgw_seed_bounds (o+l) ls a b hb
        omega
      rw [card_union_of_disjoint hDis,native_pgw_ring_exact_card o l hl,hCard]
      omega

#print axioms native_pgw_seed_pairs_clean
end
end JSP960.CriticalQuery.FixedSample
