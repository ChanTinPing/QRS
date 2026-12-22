module

public import CriticalQueryTrueResidualForestNativeEarWeightDomain
public import CriticalQueryTrueResidualForestNativeEarShort
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

def forestEncodePhysicalEar {n M : ℕ} (c : ForestCyclicEarCode V n) (h : c.outside.length<M) :
    ForestBoundedEar V n M×Bool :=
  ((c.departure,c.reentry,⟨⟨c.outside.length,h⟩,c.outside.get⟩),c.forward)

def forestDecodePhysicalEar {n M : ℕ} (s : ForestBoundedEar V n M×Bool) :
    ForestCyclicEarCode V n :=
  ⟨s.1.1,List.ofFn s.1.2.2.2,s.1.2.1,s.2⟩

theorem forest_decode_encode_physical_ear {n M : ℕ} (c : ForestCyclicEarCode V n) (h : c.outside.length<M) :
    forestDecodePhysicalEar (forestEncodePhysicalEar c h)=c := by
  cases c
  simp only [forestDecodePhysicalEar,forestEncodePhysicalEar,List.ofFn_get]

theorem forest_adjacency_open_tape_weight_one (G : SimpleGraph V) (x y : V) (j : ℕ) (f : Fin j→V)
    (h : List.IsChain G.Adj (x::(List.ofFn f++[y]))) :
    forestOpenTapeWeight (forestAdjMatrix G) j x y f=1 := by
  induction j generalizing x with
  | zero =>
    have he : G.Adj x y := by simpa using h
    simp [forestOpenTapeWeight,forestAdjMatrix,he]
  | succ j ih =>
    rw [List.ofFn_succ] at h
    change List.IsChain G.Adj (x::f 0::(List.ofFn (fun i=>f i.succ)++[y])) at h
    rw [List.isChain_cons_cons] at h
    simp [forestOpenTapeWeight,forestAdjMatrix,h.1,ih _ _ h.2]

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem forest_real_ear_domain_weight_exact {G : SimpleGraph V} {n k M : ℕ}
    [NeZero n] [NeZero k] {e : Fin n↪V} {D : Finset V}
    (A : ForestActualEarChart G (k:=k) e (fun x=>x∈D)) (hD : 3≤D.card) (i : Fin k)
    (hSize : (A.code i).outside.length<M) (q : ℝ) :
    forestActualEarWeight (forestAdjMatrix G) e q (forestEncodePhysicalEar (A.code i) hSize).1 =
      q^(A.code i).outside.length := by
  have hNZ := (List.length_pos_of_ne_nil (A.nonemptyEar i)).ne'
  have hTest : ¬((A.code i).outside.length=0 ∨ (A.code i).outside.length=1 ∧
      (A.code i).departure=(A.code i).reentry) := by
    rintro (h|⟨h,hx⟩)
    · exact hNZ h
    · exact A.short_endpoints_ne hD i h hx
  have hChain := A.hasEar i
  have hOne := forest_adjacency_open_tape_weight_one G (e (A.code i).departure) (e (A.code i).reentry)
    _ (A.code i).outside.get (by simpa only [List.ofFn_get] using hChain)
  unfold forestEncodePhysicalEar forestActualEarWeight
  dsimp only
  rw [ite_eq_right hTest,hOne,mul_one]

omit [Fintype V] in
theorem ForestActualEarChart.outside_len_le_size {G : SimpleGraph V} {n k : ℕ}
    [NeZero n] [NeZero k] {e : Fin n↪V} {D : Finset V}
    (A : ForestActualEarChart G (k:=k) e (fun x=>x∈D)) (i : Fin k) :
    (A.code i).outside.length≤D.card := by
  let b := fun j : Fin k=>(⟨(A.code j).outside,e (A.code j).reentry,(A.tail j).map e⟩ : ForestEarBlock V)
  have hN : ((List.ofFn b).flatMap ForestEarBlock.word).Nodup := A.wordValid
  have hbn : (b i).word.Nodup := (List.nodup_flatMap.mp hN).1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hn : (A.code i).outside.Nodup := (List.nodup_append.mp hbn).1
  have hs : (A.code i).outside.toFinset⊆D := by
    intro x hx
    apply (A.readout x).mpr
    exact List.mem_flatMap.mpr ⟨b i,List.mem_ofFn.mpr ⟨i,rfl⟩,
      List.mem_append_left _ (List.mem_toFinset.mp hx)⟩
  rw [←List.toFinset_card_of_nodup hn]
  exact card_le_card hs

omit [Fintype V] in
theorem ForestActualEarChart.exact_external_mass {G : SimpleGraph V} {n k : ℕ}
    [NeZero n] [NeZero k] {e : Fin n↪V} {D : Finset V}
    (A : ForestActualEarChart G (k:=k) e (fun x=>x∈D)) (q : ℝ) :
    q^(D\(univ.image e)).card=∏ i,q^(A.code i).outside.length := by
  let b := fun i : Fin k=>(⟨(A.code i).outside,e (A.code i).reentry,(A.tail i).map e⟩ : ForestEarBlock V)
  have H : ((List.ofFn b).flatMap ForestEarBlock.word).toFinset=D := by
    ext x
    exact List.mem_toFinset.trans (A.readout x).symm
  conv_lhs => rw [←H]
  have hV : ∀ B∈List.ofFn b,B.valid (fun x=>x∈univ.image e) := by
    intro B hB
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
    refine ⟨A.nonemptyEar i,?_,mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    · intro x hx hx'
      obtain ⟨j,hj,he⟩ := mem_image.mp hx'
      exact A.outside i x hx ⟨j,he⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact mem_image.mpr ⟨y,mem_univ _,rfl⟩
  rw [forest_ear_outside_mass _ _ hV A.wordValid q,List.map_ofFn,List.prod_ofFn]
  rfl

#print axioms ForestActualEarChart.exact_external_mass
#print axioms forest_real_ear_domain_weight_exact
end
end JSP960.CriticalQuery.FixedSample
