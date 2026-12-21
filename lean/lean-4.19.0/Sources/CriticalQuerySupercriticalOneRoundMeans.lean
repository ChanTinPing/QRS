module

public import CriticalQuerySupercriticalOneRoundAtomMeans
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

theorem native_card_mean_as_sum_events {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (P : FiniteLaw A) (F : A→Finset X) :
    pathMean P (fun w=>((F w).card:ℝ))=∑ x : X,eventProb P (fun w=>x∈F w) := by
  unfold pathMean eventProb
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have hC : ((F w).card:ℝ)=∑ x:X,if x∈F w then (1:ℝ) else 0 := by
    rw [←sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  dsimp only
  rw [hC,mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases h : v∈F w <;> simp [h]

def nativeFullPairRoster (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  (univ : Finset V).powersetCard 2

theorem native_full_pair_star_card {V : Type*} [Fintype V] [DecidableEq V] (a : V) :
    (nativeDegreeFilterStar (nativeFullPairRoster V) a).card=Fintype.card V-1 := by
  let S := nativeFullPairRoster V
  let E (b : ↥((univ : Finset V).erase a)) : ↥S :=
    ⟨{a,b.val},mem_powersetCard.mpr ⟨subset_univ _,Finset.card_pair
       ((mem_erase.mp b.property).1.symm)⟩⟩
  have hInj : Function.Injective E := by
    intro b b' h
    have hE : ({a,b.val}:Finset V)={a,b'.val} := congrArg Subtype.val h
    have hh : b.val∈({a,b'.val}:Finset V) := hE ▸ (by simp)
    rcases mem_insert.mp hh with hA | hB
    · exact False.elim ((mem_erase.mp b.property).1 hA)
    · exact Subtype.ext (mem_singleton.mp hB)
  have he : ((univ : Finset ↥((univ : Finset V).erase a)).image E)=nativeDegreeFilterStar S a := by
    ext e
    constructor
    · rintro h
      obtain ⟨b,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,by simp [E]⟩
    · intro h
      have hA : a∈e.val := (mem_filter.mp h).2
      have hC : e.val.card=2 := (mem_powersetCard.mp e.property).2
      obtain ⟨x,y,hxy,hP⟩ := card_eq_two.mp hC
      rw [hP] at hA
      rcases mem_insert.mp hA with hAX | hAY
      · let b : ↥((univ : Finset V).erase a) := ⟨y,mem_erase.mpr ⟨fun hh=>hxy (hAX.symm.trans hh.symm),mem_univ _⟩⟩
        exact mem_image.mpr ⟨b,mem_univ _,Subtype.ext (by change ({a,y}:Finset V)=e.val; rw [hP,hAX])⟩
      · have hay : a=y := mem_singleton.mp hAY
        let b : ↥((univ : Finset V).erase a) := ⟨x,mem_erase.mpr ⟨fun hh=>hxy (hh.trans hay),mem_univ _⟩⟩
        exact mem_image.mpr ⟨b,mem_univ _,Subtype.ext (by change ({a,x}:Finset V)=e.val; rw [hP,hay,pair_comm])⟩
  rw [←he,card_image_of_injective _ hInj,card_univ,Fintype.card_coe,card_erase_of_mem (mem_univ a),card_univ]

set_option maxHeartbeats 3200000 in
theorem native_full_one_round_reference_means {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    let S := nativeFullPairRoster V
    let P := bitField (E:=↥S) q hq h1
    pathMean P (fun w=>((nativeDegreeFilterVertices (nativeDegreeFilterSampleEdges S w) d).card:ℝ))=
      (Fintype.card V:ℝ)*nativeBinomialTail (Fintype.card V-1) d q ∧
    pathMean P (fun w=>((nativeDegreeFilterEdges (nativeDegreeFilterSampleEdges S w) d).card:ℝ))=
      ((Fintype.card V).choose 2:ℝ)*q*(nativeBinomialTail (Fintype.card V-2) (d-1) q)^2 := by
  dsimp only
  let S := nativeFullPairRoster V
  let P := bitField (E:=↥S) q hq h1
  constructor
  · rw [native_card_mean_as_sum_events]
    simp_rw [native_one_round_vertex_probability,native_full_pair_star_card]
    simp
  · let f (w : ↥S→Bool) :=
      univ.filter (fun e : ↥S=>e.val∈nativeDegreeFilterEdges (nativeDegreeFilterSampleEdges S w) d)
    have hCard (w : ↥S→Bool) : (f w).card=(nativeDegreeFilterEdges (nativeDegreeFilterSampleEdges S w) d).card := by
      rw [←card_map (f:=Function.Embedding.subtype (fun e=>e∈S))]
      congr 1
      ext e
      constructor
      · intro he
        obtain ⟨i,hi,rfl⟩ := mem_map.mp he
        exact (mem_filter.mp hi).2
      · intro he
        have he' : e∈S := by
          have hR := (mem_filter.mp he).1
          obtain ⟨i,_,rfl⟩ := mem_map.mp hR
          exact i.property
        exact mem_map.mpr ⟨⟨e,he'⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
    change pathMean P (fun w=>((nativeDegreeFilterEdges (nativeDegreeFilterSampleEdges S w) d).card:ℝ))=_
    simp_rw [←hCard]
    rw [native_card_mean_as_sum_events]
    have hE (i : ↥S) : eventProb P (fun w=>i∈f w)=
        q*(nativeBinomialTail (Fintype.card V-2) (d-1) q)^2 := by
      have hi := (mem_powersetCard.mp i.property).2
      obtain ⟨a,b,hab,hh⟩ := card_eq_two.mp hi
      have hp := native_one_round_edge_probability S i a b hab hh
        (fun j hj=>(mem_powersetCard.mp hj).2) d q hq h1
      dsimp only [S] at hp
      simp_rw [native_full_pair_star_card] at hp
      have hNat : Fintype.card V-1-1=Fintype.card V-2 := by omega
      rw [hNat] at hp
      unfold f
      simp only [mem_filter,mem_univ,true_and]
      convert hp using 1; ring
    simp_rw [hE]
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    unfold S nativeFullPairRoster
    rw [card_powersetCard,card_univ]
    ring

#print axioms native_full_one_round_reference_means
end
end JSP960.CriticalQuery.FixedSample

