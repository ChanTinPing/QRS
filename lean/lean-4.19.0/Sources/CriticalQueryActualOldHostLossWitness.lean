module

public import CriticalQueryActualProcessedPartition
public import CriticalQueryActualOldOrdinalSquare
public import CriticalQueryOrderedTripleWitness
public import CriticalQueryOldDriftQuadratic
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def labelsOrdinalEmbedding (L : List V) (hn : L.Nodup) (d : V)
    (A : AbstractOrdinalFIFO) (hL : A.known=L.length) : Fin A.known ↪ V where
  toFun k := L.getD k.val d
  inj' := by
    intro i j he
    have hi : i.val<L.length := hL ▸ i.isLt
    have hj : j.val<L.length := hL ▸ j.isLt
    change L.getD i.val d=L.getD j.val d at he
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at he
    have hJ : (⟨i.val,hi⟩ : Fin L.length)=⟨j.val,hj⟩ := List.nodup_iff_injective_getElem.mp hn he
    exact Fin.ext (show i.val=j.val from congrArg (Fin.val : Fin L.length→ℕ) hJ)

def ordinalPast (A : AbstractOrdinalFIFO) (i : Fin A.known) : Finset (Fin A.known) :=
  univ.filter (fun j=>j < i)

omit [Fintype V] in
theorem physical_past_ordinals_map (L : List V) (hn : L.Nodup) (d : V)
    (A : AbstractOrdinalFIFO) (hL : A.known=L.length) (i : Fin A.known) :
    (ordinalPast A i).map (labelsOrdinalEmbedding L hn d A hL)=(L.take i.val).toFinset := by
  classical
  ext v
  rw [mem_map,List.mem_toFinset,List.mem_iff_getElem]
  constructor
  · rintro ⟨k,hk,rfl⟩
    have hK : k.val < i.val := (mem_filter.mp hk).2
    have hj : k.val<L.length := hL ▸ k.isLt
    have hi : i.val≤L.length := by rw [←hL]; exact i.isLt.le
    have hTake : k.val<(L.take i.val).length := by simpa [List.length_take,Nat.min_eq_left hi] using hK
    refine ⟨k.val,hTake,?_⟩
    rw [List.getElem_take]
    simp [labelsOrdinalEmbedding,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  · rintro ⟨k,hk,hv⟩
    have hk' : k < i.val := hk.trans_le (by simp [List.length_take])
    have hN : k<A.known := hk'.trans i.isLt
    have hj : k<L.length := hL ▸ hN
    refine ⟨⟨k,hN⟩,mem_filter.mpr ⟨mem_univ _,hk'⟩,?_⟩
    rw [List.getElem_take] at hv
    simpa [labelsOrdinalEmbedding,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using hv

omit [Fintype V] [DecidableEq V] in
theorem offdiag_embedding_map_exact {J : Type*} [DecidableEq J] (E : J↪V) (F : Finset J) :
    (F.map E).offDiag=F.offDiag.map (E.prodMap E) := by
  ext q
  simp only [mem_offDiag,mem_map]
  constructor
  · rintro ⟨⟨a,ha,he⟩,⟨b,hb,hp⟩,hn⟩
    exact ⟨(a,b),⟨ha,hb,fun h=>hn (he.symm.trans ((congrArg E h).trans hp))⟩,Prod.ext he hp⟩
  · rintro ⟨⟨a,b⟩,⟨ha,hb,hn⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,fun h=>hn (E.injective h)⟩

theorem host_old_loss_le_distinct_ordinal_triples
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : List V) (hn : L.Nodup) (d : V)
    (A : AbstractOrdinalFIFO) (hL : A.known=L.length) (i : Fin A.known) :
    (TrueChronology.oldHistoryLoss G univ (L.take i.val).toFinset (L.getD i.val d):ℝ)≤
      oldOrdinalTripleCharge G L d id (ordinalPast A) i := by
  classical
  let E := labelsOrdinalEmbedding L hn d A hL
  let F := ordinalPast A i
  let D := (L.take i.val).toFinset
  let x := L.getD i.val d
  let U := hostHits G x univ
  have HU := true_rare_near_far G U U ∅ D Subset.rfl (by simp)
  have hLoss : TrueChronology.oldHistoryLoss G univ D x≤∑ z∈U,(hitsNat G D z).choose 2 := by
    simpa only [empty_union,hitsNat,hostHits,filter_empty,card_empty,sum_const_zero,
      zero_add,sdiff_self,bot_eq_empty,sum_empty,TrueChronology.oldHistoryLoss,U,D] using! HU
  have hBudget := ordered_triple_witness_count G U D
  have hRe (q : V×V) : (hostHits G q.1 U∩hostHits G q.2 U).card=tripleCodegree G q.1 q.2 x := by
    unfold tripleCodegree
    congr 1
    ext y
    simp only [U,neighbors,hostHits,mem_filter,mem_univ,true_and,mem_inter]
    tauto
  have hMap : D=F.map E := (physical_past_ordinals_map L hn d A hL i).symm
  rw [hMap,offdiag_embedding_map_exact,sum_map] at hBudget
  simp only [hRe,←hMap] at hBudget
  have he (q : Fin A.known×Fin A.known) (hq : q∈F.offDiag) :
      distinctTriplePayoff G (E q.1) (E q.2) x=(tripleCodegree G (E q.1) (E q.2) x:ℝ) := by
    obtain ⟨h1,h2,h3⟩:=mem_offDiag.mp hq
    have hh1 : q.1 < i := (mem_filter.mp h1).2
    have hh2 : q.2 < i := (mem_filter.mp h2).2
    exact ite_eq_left ⟨fun he=>h3 (E.injective he),fun he=>hh1.ne (E.injective he),
      fun he=>hh2.ne (E.injective he)⟩
  have hB : oldOrdinalTripleCharge G L d id (ordinalPast A) i=
      ((∑ q∈F.offDiag,tripleCodegree G (E q.1) (E q.2) x : ℕ):ℝ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl he
  change (∑ q∈F.offDiag,tripleCodegree G (E q.1) (E q.2) x)=2*(∑ z∈U,(hitsNat G D z).choose 2) at hBudget
  rw [hB,hBudget,Nat.cast_mul]
  exact_mod_cast hLoss.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))

#print axioms host_old_loss_le_distinct_ordinal_triples
end
end JSP960.CriticalQuery.FixedSample
