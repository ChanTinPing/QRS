module

public import CriticalQueryActualLateNativeReferenceForestAtomLiteral0795
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section

def nativeCyclePairBits (r : ℕ) (E : Finset (Fin r×Fin r)) : Finset (Fin r) → Bool :=
  fun S=>decide (∃ a b, (a,b)∈E ∧ S=({a,b}:Finset (Fin r)))

theorem native_cycle_pair_bits_read (r : ℕ) (E : Finset (Fin r×Fin r))
    (hE : nativePairsWellFormed E) :
    nativeReferenceCycleBitsRead r (nativeCyclePairBits r E)=E := by
  ext ⟨x,y⟩
  rw [native_reference_cycle_pairs_mem]
  constructor
  · rintro ⟨hne,hw⟩
    obtain ⟨a,b,hab,heq⟩ := decide_eq_true_eq.mp hw
    have ha : a=x∨a=y := by
      have h : a∈({x,y}:Finset (Fin r)) := by rw [heq]; simp
      simpa using h
    have hb : b=x∨b=y := by
      have h : b∈({x,y}:Finset (Fin r)) := by rw [heq]; simp
      simpa using h
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact ((hE _ _ hab).1 rfl).elim
    · exact hab
    · exact (hE _ _ hab).2
    · exact ((hE _ _ hab).1 rfl).elim
  · intro h
    exact ⟨(hE _ _ h).1,decide_eq_true_eq.mpr ⟨x,y,h,rfl⟩⟩

theorem native_cycle_pair_bits_tf (r : ℕ) (E : Finset (Fin r×Fin r))
    (hE : nativePairsWellFormed E) (hTF : NoTriangle (nativeGraphOfPairs E)) :
    erTriangleFree (univ : Finset (Fin r)) (nativeCyclePairBits r E) := by
  intro T hT hAll
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hT).2
  have hRead := native_cycle_pair_bits_read r E hE
  have eOf (x y : Fin r) (hxy : x≠y) (hx : x∈({a,b,c}:Finset (Fin r))) (hy : y∈({a,b,c}:Finset (Fin r))) :
      (nativeGraphOfPairs E).Adj x y := by
    have ht : ({x,y}:Finset (Fin r))∈({a,b,c}:Finset (Fin r)).powersetCard 2 :=
      mem_powersetCard.mpr ⟨by simp [insert_subset,hx,hy],by simp [hxy]⟩
    have hh : (x,y)∈E := by
      rw [←hRead,native_reference_cycle_pairs_mem]
      exact ⟨hxy,hAll _ ht⟩
    exact ⟨hxy,hh,(hE _ _ hh).2⟩
  exact hTF a b c (eOf a b hab (by simp) (by simp))
    (eOf a c hac (by simp) (by simp)) (eOf b c hbc (by simp) (by simp))

theorem native_cycle_pair_bits_key_witness (r : ℕ) (K : Finset ℕ)
    (C : NativeLabelledCycleBlock r)
    (hE : nativePairsWellFormed C.2) (hTF : NoTriangle (nativeGraphOfPairs C.2))
    (hK : nativeLabelledCycleKey r K C.2=C) :
    ∃ w, erTriangleFree (univ : Finset (Fin r)) w ∧
      nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)=C := by
  refine ⟨nativeCyclePairBits r C.2,native_cycle_pair_bits_tf r _ hE hTF,?_⟩
  rw [native_cycle_pair_bits_read r _ hE,hK]

#print axioms native_cycle_pair_bits_key_witness
end
end JSP960.CriticalQuery.FixedSample
