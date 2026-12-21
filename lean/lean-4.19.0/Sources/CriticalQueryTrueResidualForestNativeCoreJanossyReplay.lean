module

public import CriticalQueryTrueFIFOTranscript
public import CriticalQueryTrueResidualForestNativeCoreJanossyAtom
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def trueFIFOTracePositive (ys : List (Observation V)) : Finset V :=
  match ys with
  | [] => ∅
  | .batch _ H :: rest => H ∪ trueFIFOTracePositive rest
  | .restart x :: rest => insert x (trueFIFOTracePositive rest)

theorem TrueBFSStep.unseen_subset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {y : Observation V} (h : TrueBFSStep G S T y F) :
    F.unseen⊆T.unseen := by
  cases h
  · exact sdiff_subset
  · exact erase_subset _ _

theorem TrueBFSRun.unseen_subset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S T ys F) :
    F.unseen⊆T.unseen := by
  induction h with
  | nil => exact Subset.rfl
  | cons T U F y ys hy hys ih => exact ih.trans (hy.unseen_subset G S)

theorem TrueBFSRun.positives_exact (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S T ys F) :
    S∩(T.unseen\F.unseen)=trueFIFOTracePositive ys := by
  induction h with
  | nil => simp [trueFIFOTracePositive]
  | cons T U F y ys hy hys ih =>
    have hUF := hys.unseen_subset G S
    cases hy with
    | pop x old ho born hn hb =>
      rw [trueFIFOTracePositive,←ih,hb]
      ext v
      have hv : v∈F.unseen → v∈T.unseen ∧ v∉hostHits G x T.unseen := by
        intro hv
        exact mem_sdiff.mp (hUF hv)
      simp only [actualPop,children,hostHits,mem_inter,mem_sdiff,mem_union,mem_filter] at hv ⊢
      tauto
    | restart x hq hx hd =>
      rw [trueFIFOTracePositive,←ih]
      ext v
      obtain ⟨hxS,hxU⟩ := mem_inter.mp hx
      have hv : v∈F.unseen → v≠x ∧ v∈T.unseen := by
        intro hv
        exact mem_erase.mp (hUF hv)
      simp only [actualRestart,mem_inter,mem_sdiff,mem_insert,mem_erase]
      by_cases h : v=x
      · subst v
        have hF : x∉F.unseen := fun h=> (hv h).1 rfl
        simp [hxS,hxU,hF]
      · tauto

theorem TrueBFSRun.replay_same_inspected_sites (G : SimpleGraph V) [DecidableRel G.Adj] (S S' : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S T ys F)
    (he : S∩(T.unseen\F.unseen)=S'∩(T.unseen\F.unseen)) :
    TrueBFSRun G S' T ys F := by
  induction h with
  | nil => exact .nil _
  | cons T U F y ys hy hys ih =>
    have hUF := hys.unseen_subset G S
    have hUT := hy.unseen_subset G S
    have transport {v : V} (hT : v∈T.unseen) (hF : v∉F.unseen) : v∈S ↔ v∈S' := by
      have H := congrArg (fun X : Finset V=>v∈X) he
      simpa [hT,hF] using H
    refine .cons _ _ _ _ _ ?_ (ih ?_)
    · cases hy with
      | pop x old ho born hn hb =>
        refine .pop _ x old ho born hn ?_
        rw [hb]
        ext v
        change v∈S ∩ hostHits G x T.unseen ↔ v∈S' ∩ hostHits G x T.unseen
        simp only [mem_inter]
        by_cases hv : v∈hostHits G x T.unseen
        · have hF : v∉F.unseen := fun hF=>(mem_sdiff.mp (hUF hF)).2 hv
          simpa only [hv,and_true] using transport ((mem_filter.mp hv).1) hF
        · simp [hv]
      | restart x hq hx hd =>
        refine .restart _ x hq ?_ hd
        have hF : x∉F.unseen := fun hf=>(mem_erase.mp (hUF hf)).1 rfl
        exact mem_inter.mpr ⟨(transport (mem_inter.mp hx).2 hF).mp (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
    · ext v
      simp only [mem_inter,mem_sdiff]
      constructor
      · rintro ⟨hS,hU,hF⟩
        exact ⟨(transport (hUT hU) hF).mp hS,hU,hF⟩
      · rintro ⟨hS,hU,hF⟩
        exact ⟨(transport (hUT hU) hF).mpr hS,hU,hF⟩

theorem TrueBFSRun.same_atom_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S S' : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S T ys F) :
    TrueBFSRun G S' T ys F ↔ S'∩(T.unseen\F.unseen)=trueFIFOTracePositive ys := by
  constructor
  · exact fun H=>H.positives_exact G S'
  · intro H
    exact h.replay_same_inspected_sites G S S' ((h.positives_exact G S).trans H.symm)

theorem TrueBFSRun.seeded_janossy_atom (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S T ys F)
    (K : Finset V) (k : ℕ) (hKT : K⊆T.unseen) (hK : K⊆trueFIFOTracePositive ys)
    (hk : K.card≤k) (hT : k≤T.unseen.card) (f : Finset V→ℝ) :
    let B := T.unseen\F.unseen
    let H := trueFIFOTracePositive ys
    sliceMean T.unseen k (fun X=>if TrueBFSRun G X T ys F then f (X\B) else 0) =
      ((k.descFactorial K.card:ℕ):ℝ)/(T.unseen.card.descFactorial K.card:ℝ) *
      sliceMean (T.unseen\K) (k-K.card)
        (fun X=>if X∩(B\K)=H\K then f (X\(B\K)) else 0) := by
  classical
  dsimp only
  let B := T.unseen\F.unseen
  let H := trueFIFOTracePositive ys
  have hHB : H⊆B := by
    change trueFIFOTracePositive ys ⊆ T.unseen\F.unseen
    rw [←h.positives_exact G S]
    exact inter_subset_right
  have he (X : Finset V) : TrueBFSRun G X T ys F ↔ K⊆X ∧ X∩B=H := by
    rw [h.same_atom_iff G S X]
    exact ⟨fun hX=>⟨hK.trans (hX ▸ inter_subset_left),hX⟩,fun hX=>hX.2⟩
  simp_rw [he]
  exact forest_seeded_trace_atom_exact T.unseen K B H k hKT hK hHB hk hT f

#print axioms TrueBFSRun.seeded_janossy_atom
#print axioms TrueBFSRun.same_atom_iff
end
end JSP960.CriticalQuery.FixedSample
