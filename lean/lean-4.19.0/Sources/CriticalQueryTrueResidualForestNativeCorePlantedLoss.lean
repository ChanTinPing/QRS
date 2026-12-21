module

public import CriticalQueryTrueResidualForestNativeCorePlantedCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_planted_actual_loss (G : SimpleGraph V) [DecidableRel G.Adj]
    (D R : Finset V) (x : V) (hx : x∉D) :
    0≤degreeReal G x-((hostHits G x (actualUnseen G univ D R)).card:ℝ) ∧
    degreeReal G x-((hostHits G x (actualUnseen G univ D R)).card:ℝ)≤
      (R.card:ℝ)+∑ y∈D,codegreeOff G y x := by
  let A := neighbors G x
  let J := R∪neighborUnion G univ D
  have hCut : hostHits G x (actualUnseen G univ D R)=A\J := by
    ext v
    simp only [actualUnseen,A,J,hostHits,neighbors,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  rw [hCut]
  change 0≤(A.card:ℝ)-((A\J).card:ℝ) ∧
    (A.card:ℝ)-((A\J).card:ℝ)≤(R.card:ℝ)+∑ y∈D,codegreeOff G y x
  have hh : (A\J).card+(A∩J).card=A.card := card_sdiff_add_card_inter _ _
  have hE : (A.card:ℝ)-((A\J).card:ℝ)=((A∩J).card:ℝ) := by
    have h' : ((A\J).card:ℝ)+((A∩J).card:ℝ)=(A.card:ℝ) := by exact_mod_cast hh
    linarith only [h']
  rw [hE]
  constructor
  · positivity
  have he : A∩J=(A∩R)∪(D.biUnion (fun y=>hostHits G y A)) := by
    ext v
    simp only [J,neighborUnion,hostHits,mem_inter,mem_union,mem_biUnion,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hA,hR|⟨u,hu,h⟩⟩
      · exact Or.inl ⟨hA,hR⟩
      · exact Or.inr ⟨u,hu,hA,h⟩
    · rintro (⟨hA,hR⟩|⟨u,hu,hA,h⟩)
      · exact ⟨hA,Or.inl hR⟩
      · exact ⟨hA,Or.inr ⟨u,hu,h⟩⟩
  have hU : ((A∩J).card:ℝ)≤(R.card:ℝ)+∑ y∈D,((hostHits G y A).card:ℝ) := by
    have H : (A∩J).card≤R.card+∑ y∈D,(hostHits G y A).card := by
      rw [he]
      exact (card_union_le _ _).trans (Nat.add_le_add (card_le_card inter_subset_right) card_biUnion_le)
    exact_mod_cast H
  refine hU.trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro y hy
  simp [codegreeOff,show y≠x from fun e=>hx (e ▸ hy),A]

theorem forest_planted_fifo_actual_loss (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (seed : List V) {T : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState univ seed) ys T)
    (x : V) (hx : x∉T.processed) :
    0≤degreeReal G x-((hostHits G x T.unseen).card:ℝ) ∧
    degreeReal G x-((hostHits G x T.unseen).card:ℝ)≤
      (T.roots.card:ℝ)+∑ y∈T.processed,codegreeOff G y x := by
  have hU := h.actual_population G S univ (by simp [forestPlantedFIFOState,actualUnseen,neighborUnion])
  rw [hU]
  exact forest_planted_actual_loss G T.processed T.roots x hx

theorem forest_planted_fifo_squared_loss (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (seed : List V) {T : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState univ seed) ys T)
    (x : V) (hx : x∉T.processed) :
    (degreeReal G x-((hostHits G x T.unseen).card:ℝ))^2≤
      2*(T.roots.card:ℝ)^2+2*(T.processed.card:ℝ)*(∑ y∈T.processed,(codegreeOff G y x)^2) := by
  obtain ⟨h0,hL⟩ := forest_planted_fifo_actual_loss G S seed h x hx
  let c := fun y=>codegreeOff G y x
  let B := ∑ y∈T.processed,c y
  let R := (T.roots.card:ℝ)
  have H := sum_mul_sq_le_sq_mul_sq T.processed (fun _=>(1:ℝ)) c
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at H
  change B^2≤(T.processed.card:ℝ)*(∑ y∈T.processed,c y^2) at H
  have hS := pow_le_pow_left₀ h0 hL 2
  change (degreeReal G x-((hostHits G x T.unseen).card:ℝ))^2 ≤ (R+B)^2 at hS
  change _ ≤ 2*R^2+2*(T.processed.card:ℝ)*(∑ y∈T.processed,c y^2)
  nlinarith only [hS,H,sq_nonneg (R-B)]

#print axioms forest_planted_fifo_squared_loss
#print axioms forest_planted_fifo_actual_loss
end
end JSP960.CriticalQuery.FixedSample
