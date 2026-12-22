module

public import CriticalQueryTrueResidualForestNativeCorePlantedSliceOccupation
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset Reference FixedSample Poissonization
open scoped Classical
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem forest_packet_coordinate_event (P : I→FiniteLaw X) (i : I) (E : X→Prop) :
    eventProb (piLaw P) (fun w=>E (w i)) = eventProb (P i) E := by
  classical
  let g (j : I) (x : X) := if j=i then if E x then (P j).mass x else 0 else (P j).mass x
  have he (w : I→X) :
      (if E (w i) then (piLaw P).mass w else 0) = ∏ j,g j (w j) := by
    by_cases h : E (w i)
    · rw [ite_eq_left h]
      change (∏ j,(P j).mass (w j))=_
      apply prod_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j; simp [g,h]
      · simp [g,hj]
    · rw [ite_eq_right h]
      exact (prod_eq_zero (mem_univ i) (by simp [g,h])).symm
  unfold eventProb
  simp_rw [he]
  rw [←Fintype.piFinset_univ,sum_prod_piFinset]
  rw [prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g,hj,(P j).total]
  · simp

theorem forest_packet_root_weight_upper
    {V : Type*} [Fintype V] [DecidableEq V] (P : I→FiniteLaw X)
    (F : I→Finset V) (E : I→X→Prop) (wgt : I→ℝ)
    (h : ∀ i,eventProb (P i) (E i)≤wgt i) (v : V) :
    eventProb (piLaw P) (fun w=>∃ i,v∈F i∧E i (w i))≤∑ i∈univ.filter (fun i=>v∈F i),wgt i := by
  classical
  let T := univ.filter fun i=>v∈F i
  have H := eventProb_union_le (piLaw P) T (fun i w=>E i (w i))
  simp only [T,mem_filter,mem_univ,true_and] at H
  exact H.trans (sum_le_sum (fun i _=>by rw [forest_packet_coordinate_event]; exact h i))

theorem forest_packet_poisson_activity (lam : ℝ) (hlam : 0≤lam) :
    eventProb (window lam hlam 2) (fun z=>z≠some 0)≤lam := by
  have h : (Real.exp (-lam))≥1-lam := by linarith only [Real.add_one_le_exp (-lam)]
  have he : eventProb (window lam hlam 2) (fun z=>z≠some 0) =
      1-(window lam hlam 2).mass (some 0) := by
    have hs : (∑ z : Option (Fin 2),if z=some (0:Fin 2) then (window lam hlam 2).mass z else 0) =
        (window lam hlam 2).mass (some 0) := by rw [sum_ite_eq',ite_eq_left (mem_univ _)]
    unfold eventProb
    conv_rhs => rw [←hs,←(window lam hlam 2).total,←sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    by_cases h : z=some (0:Fin 2) <;> simp [h]
  rw [he]
  have h0 : (window lam hlam 2).mass (some 0)=Real.exp (-lam) := by simp [window,Poisson.mass]
  rw [h0]
  linarith only [h]

theorem forest_packet_poisson_duplicate (lam : ℝ) (hlam : 0≤lam) :
    (window lam hlam 2).mass none≤lam^2 := by
  have h : (Real.exp (-lam))≥1-lam := by linarith only [Real.add_one_le_exp (-lam)]
  have hs := mul_le_mul_of_nonneg_right h (show 0≤1+lam by positivity)
  simp [window,Fin.sum_univ_two,Poisson.mass] 
  nlinarith only [hs]

theorem forest_packet_poisson_good_atom (w : I→ℝ) (hw : ∀ i,0≤w i)
    (S : Finset I) :
    (piLaw (fun i=>window (w i) (hw i) 2)).mass
      (fun i=>if i∈S then some (1:Fin 2) else some 0)
      = Real.exp (-(∑ i,w i))*(∏ i∈S,w i) := by
  classical
  change (∏ i,(window (w i) (hw i) 2).mass (if i∈S then some (1:Fin 2) else some 0))=_
  have he (i : I) : (window (w i) (hw i) 2).mass (if i∈S then some (1:Fin 2) else some 0) =
      Real.exp (-w i)*(if i∈S then w i else 1) := by
    by_cases hi : i∈S <;> simp [hi,window,Poisson.mass]
  simp_rw [he]
  rw [prod_mul_distrib,←Real.exp_sum,←sum_neg_distrib,←prod_filter,filter_mem_eq_inter,univ_inter]

def forestPacketSeed {V : Type*} [DecidableEq V] (F : I→Finset V)
    (w : I→Option (Fin 2)) : Finset V :=
  (univ.filter fun i=>w i≠some 0).biUnion F

theorem forest_packet_seed_mean
    {V : Type*} [Fintype V] [DecidableEq V] (F : I→Finset V)
    (wgt : I→ℝ) (hwgt : ∀i,0≤wgt i) (v : V) :
    pathMean (piLaw (fun i=>window (wgt i) (hwgt i) 2))
      (fun w=>if v∈forestPacketSeed F w then (1:ℝ) else 0)≤
        ∑ i∈univ.filter (fun i=>v∈F i),wgt i := by
  classical
  let Q := piLaw (fun i=>window (wgt i) (hwgt i) 2)
  have he : pathMean Q (fun w=>if v∈forestPacketSeed F w then (1:ℝ) else 0)=
      eventProb Q (fun w=>∃i,v∈F i∧w i≠some 0) := by
    unfold pathMean eventProb
    apply sum_congr rfl
    intro w _
    simp only [forestPacketSeed,mem_biUnion,mem_filter,mem_univ,true_and]
    have H : (∃ i,w i≠some 0 ∧ v∈F i)↔(∃ i,v∈F i∧w i≠some 0) :=
      ⟨fun ⟨i,a,b⟩=>⟨i,b,a⟩,fun ⟨i,a,b⟩=>⟨i,b,a⟩⟩
    by_cases h : ∃ i,v∈F i∧w i≠some 0
    · simp [h,H.mpr h]
    · have h' : ¬∃ i,w i≠some 0 ∧ v∈F i := fun a=>h (H.mp a)
      rw [ite_eq_right h,ite_eq_right h',mul_zero]
  rw [he]
  exact forest_packet_root_weight_upper _ F (fun _ z=>z≠some 0) wgt
    (fun i=>forest_packet_poisson_activity _ (hwgt i)) v

#print axioms forest_packet_seed_mean
#print axioms forest_packet_poisson_activity
#print axioms forest_packet_poisson_duplicate
#print axioms forest_packet_poisson_good_atom
#print axioms forest_packet_root_weight_upper
end
end JSP960.CriticalQuery.Predictable
