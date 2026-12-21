module

public import TrueFourCycleTrueForwardForest
@[expose] public section

/-! At a genuinely differing deletion, each of its three edges is
discrepant in either the before or the after state, and an edge can
be consumed in at most two such deletions (once in either world).
Consequently counting active marks does not cost an arbitrary
power beyond the number of ever-discrepant resources. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section
variable {E : Type*} [DecidableEq E]

def livePairMultiplicity (G : Finset E × Finset E) (e : E) : ℕ :=
  (if e∈G.1 then 1 else 0)+(if e∈G.2 then 1 else 0)

theorem active_step_incidence_consumes (G : Finset E × Finset E)
    (T : SharedDeleteMark E) (e : E) :
    (if acceptLeft G.1 T ≠ acceptRight G.2 T ∧ e∈T.faces then 1 else 0) +
      livePairMultiplicity (commonDeleteStep G T) e ≤ livePairMultiplicity G e := by
  have hLsub (h : acceptLeft G.1 T=true) : T.faces ⊆ G.1 := by
    by_contra hn
    simp [acceptLeft,hn] at h
  have hRsub (h : acceptRight G.2 T=true) : T.faces ⊆ G.2 := by
    by_contra hn
    simp [acceptRight,hn] at h
  by_cases he : e∈T.faces
  · cases hL : acceptLeft G.1 T <;> cases hR : acceptRight G.2 T
    · simp [commonDeleteStep,livePairMultiplicity,hL,hR]
    · have h2 := hRsub hR he
      simp [commonDeleteStep,livePairMultiplicity,hL,hR,he,h2]
      omega
    · have h1 := hLsub hL he
      simp [commonDeleteStep,livePairMultiplicity,hL,hR,he,h1]
    · have h1 := hLsub hL he
      have h2 := hRsub hR he
      simp [commonDeleteStep,livePairMultiplicity,hL,hR,he,h1,h2]
  · cases hL : acceptLeft G.1 T <;> cases hR : acceptRight G.2 T <;>
      simp [commonDeleteStep,livePairMultiplicity,hL,hR,he]

theorem active_face_is_ever_discrepant (G : Finset E × Finset E) (T : SharedDeleteMark E)
    (hA : acceptLeft G.1 T ≠ acceptRight G.2 T) (e : E) (he : e∈T.faces) :
    e∈actualDeleteDifference G ∪ actualDeleteDifference (commonDeleteStep G T) := by
  cases hL : acceptLeft G.1 T <;> cases hR : acceptRight G.2 T
  · exact False.elim (hA (hL.trans hR.symm))
  · have h2 : e∈G.2 := by
      have h' : T.faces ⊆ G.2 := by by_contra hn; simp [acceptRight,hn] at hR
      exact h' he
    simp [actualDeleteDifference,commonDeleteStep,hL,hR,he,h2]
    tauto
  · have h1 : e∈G.1 := by
      have h' : T.faces ⊆ G.1 := by by_contra hn; simp [acceptLeft,hn] at hL
      exact h' he
    simp [actualDeleteDifference,commonDeleteStep,hL,hR,he,h1]
    tauto
  · exact False.elim (hA (hL.trans hR.symm))

theorem active_incidence_count_at_most_live (G : Finset E × Finset E)
    (L : List (SharedDeleteMark E)) (e : E) :
    (actualActiveDeleteTrace G L).countP (fun T => decide (e∈T.faces)) ≤ livePairMultiplicity G e := by
  induction L generalizing G with
  | nil => simp [actualActiveDeleteTrace]
  | cons T L ih =>
    have h := active_step_incidence_consumes G T e
    have hI := ih (commonDeleteStep G T)
    by_cases hA : acceptLeft G.1 T ≠ acceptRight G.2 T
    · by_cases he : e∈T.faces
      · simp [hA,he] at h
        simp [actualActiveDeleteTrace,hA,he]
        omega
      · simp [he] at h
        exact (by simpa [actualActiveDeleteTrace,hA,he] using hI.trans h)
    · simp only [hA,false_and,if_false,Nat.zero_add] at h
      simpa only [actualActiveDeleteTrace,if_neg hA] using hI.trans h

theorem sum_active_incidence_counts (U : Finset E) (L : List (SharedDeleteMark E))
    (h : ∀ T∈L,T.faces⊆U) :
    (∑ e∈U,L.countP (fun T => decide (e∈T.faces))) = (L.map (fun T => T.faces.card)).sum := by
  induction L with
  | nil => simp
  | cons T L ih =>
    have hPoint (e : E) : (T::L).countP (fun T => decide (e∈T.faces)) =
        (if e∈T.faces then 1 else 0) + L.countP (fun T => decide (e∈T.faces)) := by
      by_cases he : e∈T.faces <;> simp [he,Nat.add_comm]
    have hCount : (∑ e∈U, if e∈T.faces then (1:ℕ) else 0)=T.faces.card := by
      rw [←Finset.sum_filter]
      have he : U.filter (fun e => e∈T.faces)=T.faces := by
        ext e
        exact ⟨fun h => (Finset.mem_filter.mp h).2,
          fun he => Finset.mem_filter.mpr ⟨h T List.mem_cons_self he,he⟩⟩
      rw [he]
      simp
    simp only [hPoint,Finset.sum_add_distrib,hCount,ih (fun A hA => h A (List.mem_cons_of_mem _ hA)),
      List.map_cons,List.sum_cons]

theorem actual_active_size_controlled_by_ever_discrepant_union
    (G : Finset E × Finset E) (L : List (SharedDeleteMark E))
    (hSize : ∀ T∈L,T.faces.card=3) :
    3*(actualActiveDeleteTrace G L).length ≤ 2*(usedDeleteFaces (actualActiveDeleteTrace G L)).card := by
  let A := actualActiveDeleteTrace G L
  let U := usedDeleteFaces A
  have hSum := sum_active_incidence_counts U A (fun T hT e he =>
    (mem_used_delete_faces A e).mpr ⟨T,hT,he⟩)
  have hMap : A.map (fun T => T.faces.card) = A.map (fun _ => (3:ℕ)) := by
    apply List.map_congr_left
    exact fun T hT => hSize T ((actualActiveDeleteTrace_sublist G L).subset hT)
  have hConst (J : List (SharedDeleteMark E)) : (J.map (fun _ => (3:ℕ))).sum=3*J.length := by
    induction J with
    | nil => simp
    | cons T J ih => simp [ih,Nat.mul_succ,Nat.add_comm]; omega
  rw [hMap,hConst] at hSum
  change 3*A.length≤2*U.card
  rw [←hSum]
  have hP (e : E) : A.countP (fun T => decide (e∈T.faces)) ≤ 2 := by
    apply (active_incidence_count_at_most_live G L e).trans
    unfold livePairMultiplicity
    split <;> split <;> omega
  exact (Finset.sum_le_sum (fun e (_ : e∈U) => hP e)).trans_eq (by
    simp [Nat.mul_comm,_root_.nsmul_eq_mul])

end
end JSP960.TrueFourCycle

