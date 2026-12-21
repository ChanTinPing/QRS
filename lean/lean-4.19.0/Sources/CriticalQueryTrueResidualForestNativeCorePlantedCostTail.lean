module

public import CriticalQueryTrueResidualForestNativeCorePlantedRateBill
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPlantedParentHere (T : CanonicalCursor V) (f : V→ℝ) : ℝ :=
  match T.state.queue.current with
  | [] => 0
  | x::_ => f x

def forestPlantedGoodEager (G : SimpleGraph V) [DecidableRel G.Adj]
    (T₀ : CanonicalCursor V) (S : Finset V) (cost : List (Arrival (V:=V))→ℝ)
    (f : V→ℝ) (C L : ℝ) : ℕ→List (Arrival (V:=V))→Prop
  | 0,_ => True
  | n+1,h =>
    let T := canonicalHistory G T₀ h
    cost h≤C+L*forestPlantedParentHere T f ∧
      forestPlantedGoodEager G T₀ S cost f C L n (forestPlantedEagerAnswer G T S::h)

omit [Fintype V] in
theorem forest_planted_eager_cost_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (T₀ : CanonicalCursor V) (S : Finset V) (cost : List (Arrival (V:=V))→ℝ)
    (f : V→ℝ) (C L : ℝ) (n : ℕ) (h : List (Arrival (V:=V)))
    (hGood : forestPlantedGoodEager G T₀ S cost f C L n h) :
    let T := canonicalHistory G T₀ h
    rawCostSum cost (finalHistory n h (forestPlantedEagerTape G T S n)) ≤
      rawCostSum cost h+(n:ℝ)*C+L*forestPlantedParentSum G f T S n := by
  induction n generalizing h with
  | zero => simp [forestPlantedParentSum,finalHistory]
  | succ n ih =>
    let T := canonicalHistory G T₀ h
    let a := forestPlantedEagerAnswer G T S
    let T' := canonicalAdvance G T a
    obtain ⟨hLocal,hTail⟩ := hGood
    have H := ih (a::h) hTail
    change rawCostSum cost (finalHistory n (a::h) (forestPlantedEagerTape G T' S n)) ≤ _ at H
    change rawCostSum cost (finalHistory n (a::h) (forestPlantedEagerTape G T' S n)) ≤ _
    have hStep : forestPlantedParentSum G f T S (n+1) =
        forestPlantedParentHere T f+forestPlantedParentSum G f T' S n := by
      cases hQ : T.state.queue.current with
      | nil =>
        have ha : a=none := by simp [a,forestPlantedEagerAnswer,hQ]
        have hT : T'=T := by simp [T',ha,canonicalAdvance,hQ]
        rw [hT]
        cases n <;> simp [forestPlantedParentHere,forestPlantedParentSum,hQ]
      | cons x old =>
        simp [forestPlantedParentHere,forestPlantedParentSum,hQ,T',a]
    change _≤rawCostSum cost h+((n+1:ℕ):ℝ)*C+L*forestPlantedParentSum G f T S (n+1)
    rw [hStep,Nat.cast_succ,mul_add] 
    simp only [canonicalHistory,rawCostSum] at H
    have hLocal' : cost h≤C+L*forestPlantedParentHere T f := hLocal
    linarith only [H,hLocal']

theorem forest_planted_eager_cost_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset V) (k : ℕ) (hk : k≤((univ:Finset V)\K).card)
    (cost : List (Arrival (V:=V))→ℝ) (f : V→ℝ) (hf : ∀x,0≤f x)
    (C L e : ℝ) (hC : 0≤C) (hL : 0≤L) (he : 0<e) (n : ℕ) :
    let T := forestPlantedCursor K k hk
    let p := pathLaw (trueComponentKernel G T) [] n
    let score := fun w : Path (Arrival (V:=V)) n =>
      ∑ z∈(canonicalHistory G T (finalHistory n [] w)).state.processed,f z
    probability p (fun tr=>e<rawCostSum cost (finalHistory n [] tr)) ≤
      sliceMean (univ\K) k (fun X=>if forestPlantedGoodEager G T (K∪X) cost f C L n [] then 0 else 1)+
        ((n:ℝ)*C+L*pathMean p score)/e := by
  classical
  let T := forestPlantedCursor K k hk
  let E := fun w : Path (Arrival (V:=V)) n => e<rawCostSum cost (finalHistory n [] w)
  let score := fun w : Path (Arrival (V:=V)) n =>
    ∑ z∈(canonicalHistory G T (finalHistory n [] w)).state.processed,f z
  let bad := fun X : Finset V=>if forestPlantedGoodEager G T (K∪X) cost f C L n [] then (0:ℝ) else 1
  change probability (pathLaw (trueComponentKernel G T) [] n) E≤_
  have hP : retainedSliceLaw T.state.unseen T.quota T.valid=retainedSliceLaw (univ\K) k hk := by
    simp [T,forestPlantedCursor,forestPlantedFIFOState]
  rw [←forest_planted_eager_full_law G T n,hP]
  have hE : probability (mapLaw (retainedSliceLaw (univ\K) k hk)
      (fun X=>forestPlantedEagerTape G T X n)) E =
      sliceMean (univ\K) k (fun X=>if E (forestPlantedEagerTape G T X n) then (1:ℝ) else 0) := by
    change probability _ E=_
    have hp (Q : FiniteLaw (Path (Arrival (V:=V)) n)) :
        probability Q E=pathMean Q (fun w=>if E w then 1 else 0) := by
      unfold probability pathMean
      simp only [sum_filter,mul_ite,mul_one,mul_zero]
    rw [hp,pathMean_mapLaw,pathMean_sliceLaw]
    rfl
  rw [hE,pathMean_mapLaw,pathMean_sliceLaw]
  let t := fun X:Finset V=>((n:ℝ)*C+L*score (forestPlantedEagerTape G T X n))/e
  have hpoint (X : Finset V) (hX : X∈((univ:Finset V)\K).powersetCard k) :
      (if E (forestPlantedEagerTape G T X n) then (1:ℝ) else 0)≤bad X+t X := by
    let S := K∪X
    have hsub : X⊆univ\K := (mem_powersetCard.mp hX).1
    have hcard : X.card=k := (mem_powersetCard.mp hX).2
    have hU : T.state.unseen=univ\K := by simp [T,forestPlantedCursor,forestPlantedFIFOState]
    have hSX : S∩T.state.unseen=X := by
      rw [hU]
      ext v
      have h (hX : v∈X) : v∉K := (mem_sdiff.mp (hsub hX)).2
      simp only [S,mem_inter,mem_union,mem_sdiff,mem_univ,true_and]
      constructor <;> tauto
    have hq : T.quota=(S∩T.state.unseen).card := by rw [hSX,hcard]; rfl
    have hI : liveInvariant G S T.state := forest_planted_fifo_start G univ S K.toList
      (nodup_toList _) (by simp [S,subset_union_left]) (subset_univ _)
    have hTape : forestPlantedEagerTape G T X n=forestPlantedEagerTape G T S n :=
      forest_planted_eager_unseen G T X S (by rw [hSX,hU,inter_eq_left.mpr hsub]) n
    have hT0 : T.state.processed=∅ := rfl
    obtain ⟨_,_,hPar⟩ := forest_planted_eager_legal_run G T S hI hq f n
    rw [hT0,sdiff_empty] at hPar
    have hScore : 0≤score (forestPlantedEagerTape G T X n) := sum_nonneg (fun x _=>hf x)
    have ht : 0≤t X := div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC)
      (mul_nonneg hL hScore)) he.le
    by_cases hGood : forestPlantedGoodEager G T S cost f C L n []
    · have H := forest_planted_eager_cost_bound G T S cost f C L n [] hGood
      simp only [canonicalHistory,rawCostSum,zero_add] at H
      rw [hPar] at H
      change rawCostSum cost (finalHistory n [] (forestPlantedEagerTape G T S n)) ≤
        (n:ℝ)*C+L*score (forestPlantedEagerTape G T S n) at H
      rw [←hTape] at H
      rw [show bad X=0 from if_pos hGood,zero_add]
      split
      · rename_i heX
        exact (le_div_iff₀ he).mpr (by simpa only [one_mul] using (le_of_lt heX).trans H)
      · exact ht
    · rw [show bad X=1 from if_neg hGood]
      split <;> linarith only [ht]
  have hM : sliceMean (univ\K) k (fun X=>if E (forestPlantedEagerTape G T X n) then (1:ℝ) else 0) ≤
      sliceMean (univ\K) k (fun X=>bad X+t X) := by
    unfold sliceMean
    exact div_le_div_of_nonneg_right (sum_le_sum hpoint) (by positivity)
  refine hM.trans_eq ?_
  have hT : sliceMean (univ\K) k t =
      ((n:ℝ)*C+L*sliceMean (univ\K) k (fun X=>score (forestPlantedEagerTape G T X n)))/e := by
    unfold sliceMean t
    rw [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
    let B := ((univ:Finset V)\K).powersetCard k
    have hpN : B.card≠0 := by rw [show B.card=((univ:Finset V)\K).card.choose k from card_powersetCard _ _]; exact (Nat.choose_pos hk).ne'
    have hp : (B.card:ℝ)≠0 := by exact_mod_cast hpN
    have hProd : (∑ X∈B,L*score (forestPlantedEagerTape G T X n)) =
      L*(∑ X∈B,score (forestPlantedEagerTape G T X n)) := by rw [mul_sum]
    change (((B.card:ℝ)*((n:ℝ)*C)+(∑ X∈B,L*score (forestPlantedEagerTape G T X n)))/e)/(B.card:ℝ)
      = ((n:ℝ)*C+L*((∑ X∈B,score (forestPlantedEagerTape G T X n))/(B.card:ℝ)))/e
    rw [hProd]
    field_simp [hp,he.ne']
    ring
  rw [sliceMean_add,hT]
  rfl

#print axioms forest_planted_eager_cost_tail
end
end JSP960.CriticalQuery.FixedSample
