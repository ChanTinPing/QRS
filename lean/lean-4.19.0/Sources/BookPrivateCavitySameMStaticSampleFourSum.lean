module

public import BookPrivateCavitySameMStaticSampleMarginals
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem fourRoot_sum_as_disjoint_pairs (f : (Bool↪V)→(Bool↪V)→ℝ) :
    (∑ q : (Bool×Bool)↪V,f (splitRootEmbedding q false) (splitRootEmbedding q true)) =
      ∑ p : Bool↪V,∑ q∈excludedPairRoster (fun x y=> !badRootOverlap x y) p,f p q := by
  classical
  let H := fun z : (Bool↪V)×(Bool↪V)=>rootPairDisjoint z.1 z.2
  calc
    _ = ∑ z : {z // H z}, f z.1.1 z.1.2 :=
      splitFourRootEquiv.sum_comp (fun z=>f z.1.1 z.1.2)
    _ = ∑ z : (Bool↪V)×(Bool↪V),if H z then f z.1 z.2 else 0 :=
      (sum_real_indicator_as_subtype H (fun z => f z.1 z.2)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [excludedPairRoster,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : rootPairDisjoint p q <;> simp [H,badRootOverlap,h]

theorem disjoint_pair_extent (p : Bool↪V) :
    (excludedPairRoster (fun x y=> !badRootOverlap x y) p).card+
      (excludedPairRoster badRootOverlap p).card=Fintype.card (Bool↪V) := by
  classical
  let S := excludedPairRoster (fun x y : Bool↪V=> !badRootOverlap x y) p
  let T := excludedPairRoster badRootOverlap p
  change S.card+T.card=_
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    have h := (Finset.mem_filter.mp hq).2
    have h' := (Finset.mem_filter.mp hq').2
    change (!badRootOverlap p q)=true at h
    simp [h'] at h
  have hU : S∪T=Finset.univ := by
    ext q
    simp [S,T,excludedPairRoster]
  rw [←Finset.card_union_of_disjoint hd,hU,Finset.card_univ]

theorem fourRoot_card_lower :
    (Fintype.card (Bool↪V):ℝ)*((Fintype.card (Bool↪V):ℝ)-4*Fintype.card V) ≤
      (Fintype.card ((Bool×Bool)↪V):ℝ) := by
  have h := fourRoot_sum_as_disjoint_pairs (V:=V) (fun _ _=>1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  rw [h]
  have hn : (∑ _p : Bool↪V,((Fintype.card (Bool↪V):ℝ)-4*Fintype.card V))=
      (Fintype.card (Bool↪V):ℝ)*((Fintype.card (Bool↪V):ℝ)-4*Fintype.card V) := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←hn]
  apply Finset.sum_le_sum
  intro p _
  have hh := disjoint_pair_extent p
  have hb := badRootOverlap_card_le p
  have hh' : ((excludedPairRoster (fun x y=> !badRootOverlap x y) p).card:ℝ)+
      ((excludedPairRoster badRootOverlap p).card:ℝ)=Fintype.card (Bool↪V) := by exact_mod_cast hh
  have hb' : ((excludedPairRoster badRootOverlap p).card:ℝ)≤4*Fintype.card V := by exact_mod_cast hb
  linarith

end JSP960.BookPrivateCavity.SameM
