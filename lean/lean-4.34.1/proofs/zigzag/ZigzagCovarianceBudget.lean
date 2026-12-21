module

public import ZigzagCovarianceSymmetry
public import ZigzagCovariancePointwise
@[expose] public section

/-! Summing the actual two-label error against the edge-intensity square. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

private def rowMask {I : Type} (P : I → Prop) (Q : I → I → Prop) (f : I → I → ℝ) (s t : I) :=
  if P s ∧ Q s t then f s t else 0

private theorem sum_mask_rows {I : Type} [Fintype I] (P : I → Prop) (Q : I → I → Prop) (f : I → I → ℝ) :
    (∑ s, ∑ t, rowMask P Q f s t) =
      ∑ s ∈ univ.filter P, ∑ t ∈ univ.filter (Q s), f s t := by
  simp only [rowMask,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : P s <;> simp [h]

theorem pairOverlap_comm (s t : Label n b) : pairOverlap s t = pairOverlap t s := by
  unfold pairOverlap
  rw [inter_comm]

/-- All terms are nonnegative and have uniform sparse bounds. -/
theorem retainedCovariance_budget (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (lt : ∀ s, z s < 1) :
    (∑ s, ∑ t, retainedCovarianceError R θ z s t) ≤
      (b.choose 2:ℝ)*(∑ s, (fairTagged z s)^2) + contactError R θ z + 2*forcedContactError R θ z +
      2*(∑ s ∈ univ.filter (fun s => ¬ retained R s), ∑ t ∈ overlapNeighbors 2 s, fairTagged z s*fairTagged z t) +
      (∑ s ∈ univ.filter (retained R), ∑ t ∈ (overlapNeighbors 3 s).filter (retained R), taggedPair R θ z s t) +
      (b.choose 2:ℝ)*(∑ s, ∑ t ∈ overlapNeighbors 3 s, fairTagged z s*fairTagged z t) := by
  let K := Label n b
  let g := fairTagged z
  let m := taggedCovariance R θ z
  let h (s : K) := Disjoint (inside s.val) R
  let ret := retained (b:=b) R
  let ov (s t : K) := pairOverlap s t
  let c (s t : K) := s ≠ t ∧ ov s t = 2
  let L (s t : K) := s ≠ t ∧ 3 ≤ ov s t
  let D (s t : K) := if s = t then (b.choose 2:ℝ)*(g s)^2 else 0
  let G := rowMask h (fun s t => c s t ∧ h t) (fun s t => |m s t-g s*g t|)
  let F := rowMask (fun s => ret s ∧ ¬ h s) (fun s t => c s t ∧ ret t) (fun s t => |m s t-g s*g t|)
  let O := rowMask (fun s => ¬ ret s) (fun s t => s ≠ t ∧ 2 ≤ ov s t) (fun s t => g s*g t)
  let P := rowMask ret (fun s t => L s t ∧ ret t) (taggedPair R θ z)
  let Q := rowMask (fun _ => True) L (fun s t => (b.choose 2:ℝ)*(g s*g t))
  have gn (s : K) : 0 ≤ g s := by unfold g fairTagged; positivity [nn s]
  have dn (s t : K) : 0 ≤ D s t := by unfold D; split <;> positivity
  have gm (s t : K) : 0 ≤ G s t := by unfold G rowMask; split <;> positivity
  have fm (s t : K) : 0 ≤ F s t := by unfold F rowMask; split <;> positivity
  have om (s t : K) : 0 ≤ O s t := by unfold O rowMask; split <;> positivity [gn s,gn t]
  have pm (s t : K) : 0 ≤ P s t := by
    unfold P rowMask
    split
    · unfold taggedPair tiltedAbsence fieldNormaliser
      positivity [nn s,nn t]
    · rfl
  have qm (s t : K) : 0 ≤ Q s t := by unfold Q rowMask; split <;> positivity [gn s,gn t]
  have bounds (s t : K) : retainedCovarianceError R θ z s t ≤
      D s t+G s t+F s t+F t s+O s t+O t s+P s t+Q s t := by
    by_cases e : s = t
    · subst t
      rw [retainedCovarianceError_diag]
      unfold D
      simp only [ite_true]
      linarith only [gm s s,fm s s,om s s,pm s s,qm s s]
    · by_cases small : ov s t < 2
      · rw [retainedCovarianceError_disjoint R θ z s t small]
        positivity [dn s t,gm s t,fm s t,fm t s,om s t,om t s,pm s t,qm s t]
      · by_cases two : ov s t = 2
        · have two' : ov t s = 2 := (pairOverlap_comm t s).trans two
          have two₀ : pairOverlap s t = 2 := two
          have one : fairSharedPairs z s t = g s*g t := by simp [fairSharedPairs,two₀,g]
          have c₁ : c s t := ⟨e,two⟩
          have c₂ : c t s := ⟨Ne.symm e,two'⟩
          by_cases rs : ret s
          · by_cases rt : ret t
            · have exact_err : retainedCovarianceError R θ z s t = |m s t-g s*g t| := by
                rw [retainedCovarianceError,covarianceRetained,ite_eq_left (show s ≠ t ∧ retained R s ∧ retained R t from ⟨e,rs,rt⟩),one]
              by_cases hs : h s
              · by_cases ht : h t
                · rw [exact_err,show G s t = |m s t-g s*g t| from ite_eq_left ⟨hs,c₁,ht⟩]
                  linarith only [dn s t,fm s t,fm t s,om s t,om t s,pm s t,qm s t]
                · rw [exact_err,show F t s = |m t s-g t*g s| from ite_eq_left ⟨⟨rt,ht⟩,c₂,rs⟩]
                  have eq : |m s t-g s*g t| = |m t s-g t*g s| := by
                    unfold m
                    rw [taggedCovariance_comm R θ z s t,mul_comm (g s)]
                  rw [eq]
                  linarith only [dn s t,gm s t,fm s t,om s t,om t s,pm s t,qm s t]
              · rw [exact_err,show F s t = |m s t-g s*g t| from ite_eq_left ⟨⟨rs,hs⟩,c₁,rt⟩]
                linarith only [dn s t,gm s t,fm t s,om s t,om t s,pm s t,qm s t]
            · unfold retainedCovarianceError covarianceRetained
              rw [ite_eq_right (fun ht => rt ht.2.2),one,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (gn s) (gn t))]
              rw [show O t s = g t*g s from ite_eq_left ⟨rt,Ne.symm e,two'.ge⟩,mul_comm (g t)]
              linarith only [dn s t,gm s t,fm s t,fm t s,om s t,pm s t,qm s t]
          · unfold retainedCovarianceError covarianceRetained
            rw [ite_eq_right (fun hs => rs hs.2.1),one,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (gn s) (gn t))]
            rw [show O s t = g s*g t from ite_eq_left ⟨rs,e,two.ge⟩]
            linarith only [dn s t,gm s t,fm s t,fm t s,om t s,pm s t,qm s t]
        · have far : L s t := ⟨e,by omega⟩
          have charge := retainedCovarianceError_large_le R θ z nn lt s t
          have p_eq : (if s ≠ t ∧ retained R s ∧ retained R t then taggedPair R θ z s t else 0) = P s t := by
            unfold P rowMask ret
            congr 1
            apply propext
            tauto
          rw [p_eq] at charge
          rw [show Q s t = (b.choose 2:ℝ)*(g s*g t) from ite_eq_left ⟨trivial,far⟩]
          linarith only [charge,dn s t,gm s t,fm s t,fm t s,om s t,om t s]
  refine (sum_le_sum (fun s _ => sum_le_sum (fun t _ => bounds s t))).trans_eq ?_
  have SD : (∑ s, ∑ t, D s t) = (b.choose 2:ℝ)*(∑ s, (g s)^2) := by
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold D
    rw [sum_ite_eq,ite_eq_left (mem_univ s)]
  have SG : (∑ s, ∑ t, G s t) = contactError R θ z := by
    unfold G
    rw [sum_mask_rows h (fun s t => c s t ∧ h t) (fun s t => |m s t-g s*g t|)]
    simp only [contactError,contactNeighbors,overlapNeighbors,filter_filter,h,c,ov,m,g]
    refine sum_congr rfl fun s _ => ?_
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and]
    have htwo (he : pairOverlap s t = 2) : 2 ≤ pairOverlap s t := he.ge
    tauto
  have SF : (∑ s, ∑ t, F s t) = forcedContactError R θ z := by
    unfold F
    rw [sum_mask_rows (fun s => ret s ∧ ¬ h s) (fun s t => c s t ∧ ret t) (fun s t => |m s t-g s*g t|)]
    simp only [forcedContactError,overlapNeighbors,filter_filter,h,c,ov,m,g,ret]
    refine sum_congr rfl fun s _ => ?_
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and]
    have htwo (he : pairOverlap s t = 2) : 2 ≤ pairOverlap s t := he.ge
    tauto
  have SO : (∑ s, ∑ t, O s t) =
      ∑ s ∈ univ.filter (fun s => ¬ retained R s), ∑ t ∈ overlapNeighbors 2 s, g s*g t := by
    unfold O
    rw [sum_mask_rows (fun s => ¬ ret s) (fun s t => s ≠ t ∧ 2 ≤ ov s t) (fun s t => g s*g t)]
    unfold ret
    refine sum_congr (by ext s; simp only [mem_filter]) fun s _ => ?_
    congr 1
    ext t
    simp only [overlapNeighbors,ov,mem_filter,mem_univ,true_and]
  have SP : (∑ s, ∑ t, P s t) =
      ∑ s ∈ univ.filter (retained R), ∑ t ∈ (overlapNeighbors 3 s).filter (retained R), taggedPair R θ z s t := by
    unfold P
    rw [sum_mask_rows ret (fun s t => L s t ∧ ret t) (taggedPair R θ z)]
    simp only [overlapNeighbors,L,ov,ret,filter_filter]
  have SQ : (∑ s, ∑ t, Q s t) =
      (b.choose 2:ℝ)*(∑ s, ∑ t ∈ overlapNeighbors 3 s, g s*g t) := by
    unfold Q
    rw [sum_mask_rows (fun _ => True) L (fun s t => (b.choose 2:ℝ)*(g s*g t))]
    rw [filter_true,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [overlapNeighbors,L,ov,mem_filter,mem_univ,true_and]
  have SF' : (∑ s, ∑ t, F t s) = forcedContactError R θ z := (sum_comm).trans SF
  have SO' : (∑ s, ∑ t, O t s) = _ := (sum_comm).trans SO
  simp_rw [sum_add_distrib]
  rw [SD,SG,SF,SF',SO,SO',SP,SQ]
  unfold g
  ring

end Response.Zigzag.Replica.FibreRepair
