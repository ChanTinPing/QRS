module

public import TrueFourCycleNativeLatePrivateProduct
@[expose] public section

/-! Post-diagnostic paid calls in one attachment need not use different
attachment ports. They can be separated by the first side offer in the
unfolded word. The full occupied side-word cones (not just their first
coordinates) avoid the marked spine and one another. -/
namespace JSP960.TrueFourCycle
open scoped List
open Set MeasureTheory JSP960.BookJointSurvival.FirstRead
noncomputable section

def SideWordCone {A : Type*} (stem : List A) (allowed : Set A) : Set (List A) :=
  {w | ∃ a∈allowed, stem++[a]<+:w}

theorem equal_single_extensions_of_prefix {A : Type*} {stem : List A}
    {a b : A} {w : List A} (ha : stem++[a]<+:w) (hb : stem++[b]<+:w) :
    a=b := by
  rcases List.prefix_or_prefix_of_prefix ha hb with hc|hc
  · have hE := hc.eq_of_length (by simp)
    have := (List.append_right_inj stem).mp hE
    simpa using this
  · have hE := hc.eq_of_length (by simp)
    have := (List.append_right_inj stem).mp hE
    simpa using this.symm

theorem shorter_stem_extension_prefix {A : Type*} {u v w : List A}
    {a : A} (hu : u++[a]<+:w) (hv : v<+:w) (hlen : u.length<v.length) :
    u++[a]<+:v := by
  rcases List.prefix_or_prefix_of_prefix hu hv with h|h
  · exact h
  · have hL := h.length_le
    simp only [List.length_append,List.length_singleton] at hL
    exact (h.eq_of_length (by simp only [List.length_append,List.length_singleton]; omega)).symm ▸
      ⟨[],by simp⟩

theorem side_word_cones_disjoint_same_stem {A : Type*} (stem : List A)
    {S T : Set A} (h : Disjoint S T) :
    Disjoint (SideWordCone stem S) (SideWordCone stem T) := by
  rw [Set.disjoint_left] at h ⊢
  intro w hw hw'
  rcases hw with ⟨a,ha,hwa⟩
  rcases hw' with ⟨b,hb,hwb⟩
  exact h ha ((equal_single_extensions_of_prefix hwa hwb).symm ▸ hb)

theorem side_word_cones_disjoint_shorter {A : Type*} {u v : List A}
    {S T : Set A} (hLen : u.length<v.length)
    (hAvoid : ∀ a∈S,¬u++[a]<+:v) :
    Disjoint (SideWordCone u S) (SideWordCone v T) := by
  rw [Set.disjoint_left]
  intro w hw hw'
  rcases hw with ⟨a,ha,hwa⟩
  rcases hw' with ⟨b,_,hwb⟩
  exact hAvoid a ha (shorter_stem_extension_prefix hwa
    ((show v<+:v++[b] from ⟨[b],rfl⟩).trans hwb) hLen)

theorem side_word_cones_disjoint_of_equal_length {A : Type*} {u v : List A}
    {S T : Set A} (hLen : u.length=v.length) (hEq : u=v→Disjoint S T) :
    Disjoint (SideWordCone u S) (SideWordCone v T) := by
  by_cases h : u=v
  · subst v
    exact side_word_cones_disjoint_same_stem u (hEq rfl)
  rw [Set.disjoint_left]
  intro w hw hw'
  rcases hw with ⟨a,_,hwa⟩
  rcases hw' with ⟨b,_,hwb⟩
  have hu : u<+:w := (show u<+:u++[a] from ⟨[a],rfl⟩).trans hwa
  have hv : v<+:w := (show v<+:v++[b] from ⟨[b],rfl⟩).trans hwb
  exact h ((List.prefix_or_prefix_of_prefix hu hv).elim
    (fun h=>h.eq_of_length hLen) (fun h=>(h.eq_of_length hLen.symm).symm))

theorem side_word_cones_pairwise {A J : Type*} (stem : J→List A) (allowed : J→Set A)
    (hSibling : ∀ i j,i≠j→stem i=stem j→Disjoint (allowed i) (allowed j))
    (hDescend : ∀ i j,(stem i).length<(stem j).length→∀ a∈allowed i,¬stem i++[a]<+:stem j) :
    Pairwise (fun i j=>Disjoint (SideWordCone (stem i) (allowed i)) (SideWordCone (stem j) (allowed j))) := by
  intro i j hn
  rcases lt_trichotomy (stem i).length (stem j).length with hl|he|hg
  · exact side_word_cones_disjoint_shorter hl (hDescend i j hl)
  · exact side_word_cones_disjoint_of_equal_length he (hSibling i j hn)
  · exact (side_word_cones_disjoint_shorter hg (hDescend j i hg)).symm

theorem side_word_avoids_pinned_gate {A : Type*} {u v : List A} {S : Set A}
    (hGate : ∀ a∈S,¬u++[a]<+:v) :
    v∉SideWordCone u S := by
  rintro ⟨a,ha,hv⟩
  exact hGate a ha hv

variable {A J I P W : Type*} [Fintype J] [Fintype I] [Fintype P] [Fintype W]

/-- On one fixed encoded shape, each entire paired side tape is independent
of the selected pinned gate clocks after passing to the untouched coordinate
set. No distinctness of physical triangle labels is needed, only distinct
logical addresses. -/
theorem side_tapes_and_pinned_clocks_joint_product
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (word : I→List A) (stem : J→List A) (allowed : J→Set A)
    (hSibling : ∀ i j,i≠j→stem i=stem j→Disjoint (allowed i) (allowed j))
    (hDescend : ∀ i j,(stem i).length<(stem j).length→∀ a∈allowed i,¬stem i++[a]<+:stem j)
    (pin : P↪I) (side : J→W↪I)
    (hPin : ∀ j p a,a∈allowed j→¬stem j++[a]<+:word (pin p))
    (hSide : ∀ j w,word (side j w)∈SideWordCone (stem j) (allowed j)) :
    MeasurePreserving (fun x : I→ℝ=>(fun p=>x (pin p),fun j w=>x (side j w)))
      (JSP960.PriorityClockLaw.clockMeasure μ)
      ((JSP960.PriorityClockLaw.clockMeasure μ : Measure (P→ℝ)).prod
        (Measure.pi (fun _ : J=>
          (JSP960.PriorityClockLaw.clockMeasure μ : Measure (W→ℝ))))) := by
  classical
  letI : IsProbabilityMeasure (JSP960.PriorityClockLaw.clockMeasure μ : Measure (P→ℝ)) := by
    unfold JSP960.PriorityClockLaw.clockMeasure
    infer_instance
  letI : IsProbabilityMeasure (JSP960.PriorityClockLaw.clockMeasure μ : Measure (J×W→ℝ)) := by
    unfold JSP960.PriorityClockLaw.clockMeasure
    infer_instance
  letI : ∀ _ : J, IsProbabilityMeasure (JSP960.PriorityClockLaw.clockMeasure μ : Measure (W→ℝ)) :=
    fun _=>by unfold JSP960.PriorityClockLaw.clockMeasure; infer_instance
  let k : P⊕(J×W)↪I := ⟨Sum.elim pin (fun p=>side p.1 p.2),by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (pin.injective h)
      | inr b =>
        have hW := hSide b.1 b.2
        change pin a=side b.1 b.2 at h
        rw [←h] at hW
        exact (side_word_avoids_pinned_gate (hPin b.1 a) hW).elim
    | inr a =>
      cases b with
      | inl b =>
        have hW := hSide a.1 a.2
        change side a.1 a.2=pin b at h
        rw [h] at hW
        exact (side_word_avoids_pinned_gate (hPin a.1 b) hW).elim
      | inr b =>
        have hh : a.1=b.1 := by
          apply Classical.byContradiction
          intro hne
          have hD := side_word_cones_pairwise stem allowed hSibling hDescend hne
          have ha := hSide a.1 a.2
          have hb := hSide b.1 b.2
          change side a.1 a.2=side b.1 b.2 at h
          rw [h] at ha
          exact Set.disjoint_left.mp hD ha hb
        change side a.1 a.2=side b.1 b.2 at h
        rw [hh] at h
        have hx : a.2=b.2 := (side b.1).injective h
        exact congrArg Sum.inr (Prod.ext hh hx)⟩
  have h₀ := clock_marginal_embedding μ k
  have h₁ := measurePreserving_sumPiEquivProdPi (fun _ : P⊕(J×W)=>μ)
  have h₂ := (MeasurePreserving.id (JSP960.PriorityClockLaw.clockMeasure μ : Measure (P→ℝ))).prod
    (curry_product_clock_preserving (J:=J) (W:=W) μ)
  exact h₂.comp (h₁.comp h₀)

end
end JSP960.TrueFourCycle

