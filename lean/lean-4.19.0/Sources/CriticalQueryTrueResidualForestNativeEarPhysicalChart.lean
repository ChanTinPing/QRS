module

public import CriticalQueryTrueResidualForestNativeEarArcLift
public import CriticalQueryTrueResidualForestNativeEarChunkIndex
public import CriticalQueryTrueResidualForestNativeEarRotate
public import CriticalQueryTrueResidualForestNativeEarContained
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

def ForestEarBlock.endSite (b : ForestEarBlock V) := (b.reentry::b.polygonTail).getLastD b.reentry

theorem forest_ear_word_last (b : ForestEarBlock V) : b.word.getLast?=some b.endSite := by
  unfold ForestEarBlock.word ForestEarBlock.endSite
  rw [List.getLast?_append_of_ne_nil _ (by simp : b.reentry::b.polygonTail≠[])]
  simp only [List.getLastD_eq_getLast?]
  cases h : (b.reentry::b.polygonTail).getLast? with
  | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp h))
  | some x => rfl

theorem forest_ear_subword_nodup (E : List (ForestEarBlock V))
    (h : (E.flatMap ForestEarBlock.word).Nodup) (b : ForestEarBlock V) (hb : b∈E) :
    (b.reentry::b.polygonTail).Nodup := by
  induction E with
  | nil => simp at hb
  | cons e E ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨h1,h2,hd⟩ := List.nodup_append.mp h
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (List.nodup_append.mp h1).2.1
    · exact ih h2 hb

structure ForestActualEarChart (G : SimpleGraph V) {n k : ℕ} [NeZero n] [NeZero k]
    (e : Fin n↪V) (D : V→Prop) where
  code : Fin k→ForestCyclicEarCode V n
  tail : Fin k→List (Fin n)
  hasArc : ∀ i,(code i).arcSpec (code (i+1)) (tail i)
  hasEar : ∀ i,List.IsChain G.Adj (e (code i).departure::((code i).outside++[e (code i).reentry]))
  nonemptyEar : ∀ i,(code i).outside≠[]
  outside : ∀ i x,x∈(code i).outside→¬∃ j,e j=x
  wordValid : (List.ofFn (fun i : Fin k=>
    (⟨(code i).outside,e (code i).reentry,(tail i).map e⟩ : ForestEarBlock V))).flatMap
    ForestEarBlock.word |>.Nodup
  readout : ∀ x,D x↔x∈(List.ofFn (fun i : Fin k=>
    (⟨(code i).outside,e (code i).reentry,(tail i).map e⟩ : ForestEarBlock V))).flatMap ForestEarBlock.word

theorem ForestActualEarChart.code_injective (G : SimpleGraph V) {n k : ℕ} [NeZero n] [NeZero k]
    (e : Fin n↪V) (D₁ D₂ : V→Prop)
    (A : ForestActualEarChart G (k:=k) e D₁) (B : ForestActualEarChart G (k:=k) e D₂)
    (h : A.code=B.code) : D₁=D₂ := by
  have hA := A.hasArc
  rw [h] at hA
  have ht := forest_ear_full_arc_completion_unique B.code A.tail B.tail hA B.hasArc
  funext x
  exact propext ((A.readout x).trans (by rw [h,ht]; exact (B.readout x).symm))

theorem forest_physical_blocks_to_chart (G : SimpleGraph V)
    (n k : ℕ) [NeZero n] (e : Fin n↪V)
    (hE : ∀ x y,G.Adj (e x) (e y)→y=x+1 ∨ y=x-1)
    (b : Fin (k+1)→ForestEarBlock V)
    (hvalid : ∀ i,(b i).valid (fun x=>∃ j,e j=x))
    (hN : ((List.ofFn b).flatMap ForestEarBlock.word).Nodup)
    (hc : forestChunkCycle G.Adj ((List.ofFn b).flatMap ForestEarBlock.word)) :
    Nonempty (ForestActualEarChart G (k:=k+1) e (fun x=>x∈(List.ofFn b).flatMap ForestEarBlock.word)) := by
  let u := Function.invFun e
  have he (x : V) (hx : ∃ i,e i=x) : e (u x)=x := Function.invFun_eq hx
  have hRe (i : Fin (k+1)) : e (u (b i).reentry)=(b i).reentry := he _ (hvalid i).2.2.1
  have hEnd (i : Fin (k+1)) : ∃ j,e j=(b i).endSite := by
    have H : (b i).endSite∈(b i).reentry::(b i).polygonTail := by
      unfold ForestEarBlock.endSite
      rw [List.getLastD_cons]
      exact List.getLastD_mem_cons
    rcases List.mem_cons.mp H with h|h
    · rw [h]
      exact (hvalid i).2.2.1
    · exact (hvalid i).2.2.2 _ h
  have hW : ∀ x∈List.ofFn b,x.word≠[] := by
    intro x hx
    unfold ForestEarBlock.word
    simp
  obtain ⟨hI,hC⟩ := forest_flatMap_chunk_cycle G.Adj ForestEarBlock.word (List.ofFn b) hW hc
  have hAdj := forest_chunk_cycle_ofFn_get _ k b hC
  have hBlk (i : Fin (k+1)) : List.IsChain G.Adj (b i).word := hI _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hArc (i : Fin (k+1)) : ∃ (d : Bool) (t : List (Fin n)),
      t.map e=(b i).polygonTail ∧ t.length<n ∧
      List.IsChain (fun x y=>y=forestPolygonDirection n d x) (u (b i).reentry::t) := by
    apply forest_ear_polygon_arc_chart G n e (u (b i).reentry) (b i).polygonTail hE (hvalid i).2.2.2
    · rw [hRe i]
      exact forest_ear_subword_nodup _ hN _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · rw [hRe i]
      exact (forest_ear_chunk_inner G.Adj _ (hBlk i)).2
  choose d t hT hLt hA using hArc
  let code := fun i : Fin (k+1)=> (⟨u (b (i-1)).endSite,(b i).outside,u (b i).reentry,d i⟩ : ForestCyclicEarCode V n)
  have hRebuild : (fun i : Fin (k+1)=>
      (⟨(code i).outside,e (code i).reentry,(t i).map e⟩ : ForestEarBlock V))=b := by
    funext i
    cases h : b i
    simp only [code,hRe i,hT i]
    exact h.symm ▸ rfl
  refine ⟨⟨code,t,?_,?_,fun i=>(hvalid i).1,fun i=>(hvalid i).2.1,?_,?_⟩⟩
  · intro i
    refine ⟨hLt i,hA i,?_⟩
    apply e.injective
    rw [←List.getLastD_map (f:=fun j=>e j) (l:=(code i).reentry::t i) (a:=(code i).reentry)]
    change ((u (b i).reentry::t i).map e).getLastD (e (u (b i).reentry))=
      e (u (b (i+1-1)).endSite)
    rw [List.map_cons,hT i,hRe i,add_sub_cancel_right,he _ (hEnd i)]
    rfl
  · intro i
    have H := hAdj (i-1)
    rw [sub_add_cancel] at H
    dsimp only [forestChunkFollows] at H
    have hh : (b i).outside≠[] := (hvalid i).1
    obtain ⟨x,xs,hx⟩ := List.exists_cons_of_ne_nil hh
    have hr := (forest_ear_chunk_inner G.Adj _ (hBlk i)).1
    rw [hx] at hr
    have hL : G.Adj (b (i-1)).endSite x := by
      apply H
      · rw [forest_ear_word_last]; simp
      · simp [ForestEarBlock.word,hx]
    change List.IsChain G.Adj (e (u (b (i-1)).endSite)::((b i).outside++[e (u (b i).reentry)]))
    rw [hRe i,he _ (hEnd (i-1)),hx]
    exact List.isChain_cons_cons.mpr ⟨hL,hr⟩
  · simpa only [hRebuild] using hN
  · intro x
    rw [hRebuild]

theorem forest_length_le_flatMap_nonempty (W : V→List V) (l : List V)
    (hW : ∀ a∈l,W a≠[]) : l.length≤(l.flatMap W).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := List.length_pos_of_ne_nil (hW a List.mem_cons_self)
    have H := ih (fun x hx=>hW x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem forest_intersecting_distinct_cycles_to_chart (G : SimpleGraph V)
    (n m : ℕ) [NeZero n]
    (hm : 3≤m+1) (e : Fin n↪V)
    (he : ∀ x y,G.Adj (e x) (e y)→y=x+1 ∨ y=x-1)
    (g : Fin (m+1)→V) (hg : Function.Injective g)
    (hAdj : ∀ i,G.Adj (g i) (g (i+1)))
    (hIn : ∃ i j,e j=g i)
    (hDifferent : ¬∀ x,(∃ i,g i=x)↔(∃ j,e j=x)) :
    ∃ k : ℕ,k+1≤m+1 ∧ Nonempty (ForestActualEarChart G (k:=k+1) e (fun x=>∃ i,g i=x)) := by
  classical
  let P := fun x=>∃ j,e j=x
  have hout : ∃ i,¬P (g i) := by
    by_contra! h
    exact hDifferent (forest_inside_chordless_support_equal G n (m+1) hm e g hg hAdj he h)
  obtain ⟨a,l,ha,hLast,hN,hC,hWrap,hU⟩ := forest_cycle_linearize_outside G P m (by omega)
    g hg hAdj hIn hout
  obtain ⟨E,hE,hVal,hWord⟩ := forest_ear_block_decompose P a l ha hLast
  have hLen : (a::l).length=m+1 := by
    have he' : (a::l).toFinset=univ.image g := by
      ext x
      simp only [List.mem_toFinset,hU,mem_image,mem_univ,true_and]
    have H := List.toFinset_card_of_nodup hN
    rw [he',card_image_of_injective _ hg,card_univ,Fintype.card_fin] at H
    exact H.symm
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ((List.length_pos_of_ne_nil hE).ne')
  have hk' : E.length=k+1 := hk
  let b : Fin (k+1)→ForestEarBlock V := fun i=>E.get (Fin.cast hk'.symm i)
  have hB : List.ofFn b=E := by
    apply List.ext_get (by simp [hk'])
    intro j hj₁ hj₂
    rw [List.get_ofFn]
    rfl
  have hValid (i : Fin (k+1)) : (b i).valid P := hVal _ (List.get_mem _ _)
  have hAll : forestChunkCycle G.Adj ((List.ofFn b).flatMap ForestEarBlock.word) := by
    rw [hB,hWord]
    refine ⟨hC,?_⟩
    rw [List.getLast?_eq_some_getLast (by simp : a::l≠[])]
    intro x hx y hy
    have Hx : x=(a::l).getLast (by simp) := (show (a::l).getLast (by simp)=x from by simpa using hx).symm
    have Hy : y=a := (show a=y from by simpa using hy).symm
    simpa only [Hx,Hy] using hWrap
  have hNo : ((List.ofFn b).flatMap ForestEarBlock.word).Nodup := by rw [hB,hWord]; exact hN
  have hSize : k+1≤m+1 := by
    rw [←hk',←hLen,←hWord]
    have H (B : ForestEarBlock V) : B.word≠[] := by unfold ForestEarBlock.word; simp
    induction E generalizing k with
    | nil => simp
    | cons B E ih =>
      have hL := List.length_pos_of_ne_nil (H B)
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have hE : E.length≤(E.flatMap ForestEarBlock.word).length := by
        clear * - H
        induction E with
        | nil => simp
        | cons C E ih =>
          have := List.length_pos_of_ne_nil (H C)
          simp only [List.flatMap_cons,List.length_append,List.length_cons]
          omega
      omega
  obtain ⟨C⟩ := forest_physical_blocks_to_chart G n k e he b hValid hNo hAll
  have hCorrect : (fun x=>x∈(List.ofFn b).flatMap ForestEarBlock.word)=(fun x=>∃ i,g i=x) := by
    funext x
    rw [hB,hWord]
    exact propext (hU x)
  exact ⟨k,hSize,hCorrect ▸ ⟨C⟩⟩

#print axioms forest_intersecting_distinct_cycles_to_chart
#print axioms forest_physical_blocks_to_chart
#print axioms ForestActualEarChart.code_injective
end
end JSP960.CriticalQuery.FixedSample
