module

public import CriticalQueryActualLateMarkDebtRows
public import CriticalQueryActualLateBernoulliMarker
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section

variable {A C X : Type*} [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem sole_singleton_mark_inverse (a : Option A) :
    soleMark (singletonMark a)=a := by
  cases a with
  | none =>
    change soleMark (∅ : Finset A)=none
    cases he : soleMark (∅ : Finset A) with
    | none => rfl
    | some i =>
      have h := (soleMark_some_iff (∅ : Finset A) i).mp he
      have hm : i∈(∅ : Finset A) := by rw [h]; exact mem_singleton_self i
      simp at hm
  | some i => exact (soleMark_some_iff ({i}:Finset A) i).mpr rfl

omit [Fintype X] [DecidableEq X] in
theorem categorical_compression_tv (P : FiniteLaw (Finset A)) (Q : FiniteLaw (Option A)) :
    halfMassL1 (mapLaw P soleMark) Q ≤ halfMassL1 P (mapLaw Q singletonMark) := by
  have h := halfMassL1_mapLaw_contraction P (mapLaw Q singletonMark) soleMark
  rw [map_comp_law] at h
  have he : (soleMark ∘ singletonMark)=(id : Option A→Option A) :=
    funext sole_singleton_mark_inverse
  rw [he] at h
  have hi : mapLaw Q id=Q := by
    apply finite_law_eq_of_path_means
    intro f
    rw [pathMean_mapLaw]
    rfl
  rw [hi] at h
  exact h

omit [Fintype X] [DecidableEq X] [DecidableEq A] in
theorem physical_multimark_probability_le_weight (P : FiniteLaw (Finset A)) :
    probability P (fun H=>2≤H.card) ≤ markMultiWeight P := by
  classical
  unfold probability markMultiWeight
  apply sum_le_sum
  intro H _
  by_cases h : 2≤H.card
  · simp only [ite_eq_left h]
    have hc : (1:ℝ)≤H.card := by exact_mod_cast (show (1:ℕ)≤H.card from by omega)
    exact le_mul_of_one_le_right (P.nonneg H) hc
  · simp only [ite_eq_right h,le_refl]

omit [DecidableEq X] in
theorem fixed_count_deterministic_stamps_disagreement
    {Z : Type*} [Fintype Z] [DecidableEq Z]
    (M : List (C×X)→C→FiniteLaw X) (b g : List (C×X)→C→X→Z)
    (B : List (C×X)→C→ℝ)
    (hB : ∀ H c,probability (M H c) (fun x=>b H c x≠g H c x)≤B H c)
    (n : ℕ) (h : List (C×X)) (c : Path C n) :
    probability (fixedCountExplicitUpdates M n h c)
      (fun w=>fixedCountStampedTruth b n h c w≠fixedCountStampedTruth g n h c w)≤
      fixedCountExpectedMarkDebt M B n h c := by
  classical
  induction n generalizing h with
  | zero =>
    unfold probability
    rw [show fixedCountExpectedMarkDebt M B 0 h c = 0 from rfl]
    apply le_of_eq
    apply sum_eq_zero
    intro w _
    exact ite_eq_right (fun he => he rfl)

  | succ n ih =>
    let P := M h c.1
    let Q := fun x=>fixedCountExplicitUpdates M n ((c.1,x)::h) c.2
    let E := fun z : X×Path X n=>b h c.1 z.1≠g h c.1 z.1
    let F := fun z : X×Path X n =>fixedCountStampedTruth b n ((c.1,z.1)::h) c.2 z.2≠
      fixedCountStampedTruth g n ((c.1,z.1)::h) c.2 z.2
    have hInc (z : X×Path X n) (hZ : fixedCountStampedTruth b (n+1) h c z≠
        fixedCountStampedTruth g (n+1) h c z) : E z ∨ F z := by
      by_contra hNo
      have h₁ : b h c.1 z.1=g h c.1 z.1 := of_not_not (fun h=>hNo (Or.inl h))
      have h₂ : fixedCountStampedTruth b n ((c.1,z.1)::h) c.2 z.2=
          fixedCountStampedTruth g n ((c.1,z.1)::h) c.2 z.2 :=
        of_not_not (fun h=>hNo (Or.inr h))
      apply hZ
      simp only [fixedCountStampedTruth,h₁,h₂]
      rfl
    change probability (join P Q) _≤B h c.1+pathMean P (fun x=>fixedCountExpectedMarkDebt M B n ((c.1,x)::h) c.2)
    apply ((probability_mono (join P Q) _ _ hInc).trans (probability_union_le _ _ _)).trans
    apply add_le_add
    · rw [probability_join]
      have he' (x : X) : probability (Q x) (fun y=>E (x,y))=(if b h c.1 x≠g h c.1 x then 1 else 0) := by
        exact probability_const (Q x) (b h c.1 x≠g h c.1 x)
      simp_rw [he',mul_ite,mul_one,mul_zero]
      apply le_trans _ (hB h c.1)
      unfold probability
      apply le_of_eq
      apply sum_congr rfl
      intro x _
      by_cases hx : b h c.1 x≠g h c.1 x <;> simp [P,hx]
    · rw [probability_join]
      unfold pathMean
      exact sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left
        (ih ((c.1,x)::h) c.2) (P.nonneg x))

omit [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X] in
theorem map_path_singleton_stamp
    (g : List (C×X)→C→X→Option A)
    (n : ℕ) (h : List (C×X)) (c : Path C n) (w : Path X n) :
    mapPath (fun z : X×Option A=>(z.1,singletonMark z.2)) n
      (fixedCountStampedTruth g n h c w)=
        fixedCountStampedTruth (fun h c x=>singletonMark (g h c x)) n h c w := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change ((w.1,singletonMark (g h c.1 w.1)),mapPath (fun z : X×Option A=>(z.1,singletonMark z.2)) n
      (fixedCountStampedTruth g n ((c.1,w.1)::h) c.2 w.2)) = _
    rw [ih]
    rfl

/-- Complete literal set of surplus edges compared to causal categorical
rows on a fixed count script. Any lost second marker is paid in addition
to the exact one-row physical approximation. -/
theorem fixed_count_exact_sets_to_causal_raw_tv
    (M : List (C×X)→C→FiniteLaw X) (g : List (C×X)→C→X→Finset A)
    (raw : List (C×X)→C→FiniteLaw (Option A)) (B D : List (C×X)→C→ℝ)
    (hB : ∀ h c,halfMassL1 (mapLaw (M h c) (g h c)) (mapLaw (raw h c) singletonMark)≤B h c)
    (hD : ∀ h c,markMultiWeight (mapLaw (M h c) (g h c))≤D h c)
    (n : ℕ) (h : List (C×(X×Option A))) (c : Path C n) :
    let U := fixedCountCausalMarkKernel M
      (fixedCountMaximalRawAttachment M (fun h c x=>soleMark (g h c x)) raw none)
    let P := fixedCountExplicitUpdates U n h c
    let F := fixedCountExplicitUpdates M n (h.map eraseCountMark) c
    halfMassL1 (mapLaw F (fixedCountStampedTruth g n (h.map eraseCountMark) c))
      (mapLaw P (mapPath (fun z : X×Option A=>(z.1,singletonMark z.2)) n))≤
       fixedCountExpectedMarkDebt M B n (h.map eraseCountMark) c+
       fixedCountExpectedMarkDebt M D n (h.map eraseCountMark) c := by
  let g' := fun h c x=>soleMark (g h c x)
  let g'' := fun h c x=>singletonMark (g' h c x)
  let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g' raw none)
  let P := fixedCountExplicitUpdates U n h c
  let F := fixedCountExplicitUpdates M n (h.map eraseCountMark) c
  let f := mapPath (fun z : X×Option A=>(z.1,singletonMark z.2)) n
  let exactLaw := mapLaw F (fixedCountStampedTruth g n (h.map eraseCountMark) c)
  let clipped := mapLaw F (fixedCountStampedTruth g'' n (h.map eraseCountMark) c)
  have hb (h : List (C×X)) (c : C) : halfMassL1 (mapLaw (M h c) (g' h c)) (raw h c)≤B h c := by
    have ht := categorical_compression_tv (mapLaw (M h c) (g h c)) (raw h c)
    rw [map_comp_law] at ht
    exact ht.trans (hB h c)
  have hd (h : List (C×X)) (c : C) :
      probability (M h c) (fun x=>g h c x≠g'' h c x) ≤D h c := by
    have e : (fun x=>g h c x≠g'' h c x)=(fun x=>2≤(g h c x).card) := by
      funext x
      apply propext
      exact differs_from_soleMark_iff (g h c x)
    rw [e,←probability_push_iff (M h c) (g h c) (fun H=>2≤H.card)]
    exact (physical_multimark_probability_le_weight _).trans (hD h c)
  have hF : halfMassL1 exactLaw clipped≤fixedCountExpectedMarkDebt M D n (h.map eraseCountMark) c :=
    (halfMassL1_maps_same_sample _ _ _).trans
      (fixed_count_deterministic_stamps_disagreement M g g'' D hd n (h.map eraseCountMark) c)
  have hC : mapLaw (mapLaw F (fixedCountStampedTruth g' n (h.map eraseCountMark) c)) f=clipped := by
    rw [map_comp_law]
    unfold clipped
    congr 1
    funext w
    exact map_path_singleton_stamp g' n (h.map eraseCountMark) c w
  have hT : halfMassL1 clipped (mapLaw P f)≤fixedCountExpectedMarkDebt M B n (h.map eraseCountMark) c := by
    rw [←hC]
    exact (halfMassL1_mapLaw_contraction _ _ f).trans
      (fixed_count_causal_raw_replacement_tv M g' raw none B hb n h c)
  exact (halfMassL1_triangle _ clipped _).trans ((add_le_add hF hT).trans_eq (add_comm _ _))

#print axioms fixed_count_exact_sets_to_causal_raw_tv
end
end JSP960.CriticalQuery.Predictable

