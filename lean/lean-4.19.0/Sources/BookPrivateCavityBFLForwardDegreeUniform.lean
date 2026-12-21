module

public import BookPrivateCavityBFLForwardDegreeExp
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

private theorem trackingHit_congr_under_invariant
    (T : Finset Offer) (F : Finset Edge) (P Q S I : TrackingState → Prop)
    (hAgree : ∀ z, I z → (P z ↔ Q z))
    (hNext : ∀ z, I z → ∀ u ∈ ordinaryChoices T z.graph F, I (trackingNext T F z u))
    (n : ℕ) (s : TrackingState) (hI : I s) :
    trackingHit T F S P n s = trackingHit T F S Q n s := by
  classical
  induction n generalizing s with
  | zero =>
    simp only [trackingHit,trackingExpect_zero,trackingBit]
    rw [propext (hAgree _ hI)]
  | succ n ih =>
    by_cases hP : P s
    · rw [trackingHit_now T F S P _ _ hP,trackingHit_now T F S Q _ _ ((hAgree _ hI).mp hP)]
    · have hQ : ¬Q s := fun h => hP ((hAgree _ hI).mpr h)
      by_cases hS : S s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
      · rw [trackingHit_stop T F S P _ _ hP hS,trackingHit_stop T F S Q _ _ hQ hS]
      · push Not at hS
        rw [trackingHit_go T F S P _ _ hP hS.1 hS.2,trackingHit_go T F S Q _ _ hQ hS.1 hS.2]
        congr 1
        exact Finset.sum_congr rfl fun u hu => ih (trackingNext T F s u) (hNext s hI u hu)

noncomputable def trackedDegreeStar (U : Graph) (v : ℕ) : Finset Edge := by
  classical
  exact (U.filter (incident v)).toFinset

theorem inducedTrackCount_trackingDegreeStar {U g : Graph} (v : ℕ) (hN : g.Nodup)
    (hSub : g.toFinset ⊆ U.toFinset) :
    inducedTrackCount (trackedDegreeStar U v) g = degree g v := by
  classical
  have he : g.toFinset ∩ trackedDegreeStar U v = (g.filter (incident v)).toFinset := by
    ext e
    simp only [Finset.mem_inter,trackedDegreeStar,List.mem_toFinset,List.mem_filter]
    have hS : e ∈ g → e ∈ U := fun h => List.mem_toFinset.mp (hSub (List.mem_toFinset.mpr h))
    tauto
  rw [inducedTrackCount,he,List.toFinset_card_of_nodup (List.Nodup.filter _ hN)]
  exact (List.countP_eq_length_filter).symm

theorem normalized_degree_hit_exponential (T : Finset Offer) (v : ℕ)
    (stop : TrackingState → Prop) (m₀ δ a A : ℝ) (n : ℕ) (s : TrackingState)
    (hnodup : s.graph.Nodup) (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (h0 : s.index=0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (ha : 0 ≤ a) (hA : 0 < A)
    (hInit : (degree s.graph v:ℝ)+a ≤ A)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(n:ℝ))) ≤ a/(32*A))
    (hgood : ∀ z, ¬stop z → z.index < n → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ z.graph, (1-δ)*D ≤ ((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ) ≤ (1+δ)*D) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤ |(degree z.graph v:ℝ)/p z.index-(degree s.graph v:ℝ)|)
      n s ≤ 2*Real.exp (-(p n)*a^2/(144*A)) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let F := trackedDegreeStar s.graph v
  let I (z : TrackingState) := z.graph.Nodup ∧ z.graph.toFinset ⊆ s.graph.toFinset
  have hInit' : (inducedTrackCount F s.graph:ℝ)+a ≤ A := by
    rw [inducedTrackCount_trackingDegreeStar v hnodup Finset.Subset.rfl]
    exact hInit
  have H := inducedTracking_hit_abs_exponential T F stop m₀ δ a A n s hm₀ hm h0
    hδ hδ' ha hA hInit' hδlog hgood
  let P (z : TrackingState) := z.index ≤ n ∧ a ≤
    |(degree z.graph v:ℝ)/p z.index-(degree s.graph v:ℝ)|
  let Q (z : TrackingState) := z.index ≤ n ∧ a ≤
    |(inducedTrackCount F z.graph:ℝ)/p z.index-(inducedTrackCount F s.graph:ℝ)|
  have hEq (z : TrackingState) (hz : I z) : P z ↔ Q z := by
    simp only [P,Q, F,inducedTrackCount_trackingDegreeStar v hz.1 hz.2,
      inducedTrackCount_trackingDegreeStar v hnodup Finset.Subset.rfl]
  have hNext (z : TrackingState) (hz : I z) (t : Offer)
      (_ : t ∈ ordinaryChoices T z.graph ∅) : I (trackingNext T ∅ z t) := by
    refine ⟨remove_nodup hz.1 _,?_⟩
    intro e he
    exact hz.2 (List.mem_toFinset.mpr (mem_of_mem_remove (List.mem_toFinset.mp he)))
  exact (trackingHit_congr_under_invariant T ∅ P Q _ I hEq hNext n s
    ⟨hnodup,Finset.Subset.rfl⟩).trans_le H

theorem allDegrees_normalized_hit_exponential (T : Finset Offer) (V : Finset ℕ)
    (stop : TrackingState → Prop) (m₀ δ a A : ℝ) (n : ℕ) (s : TrackingState)
    (hnodup : s.graph.Nodup) (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ)) (h0 : s.index=0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (ha : 0 ≤ a) (hA : 0 < A)
    (hInit : ∀ v ∈ V, (degree s.graph v:ℝ)+a ≤ A)
    (hδlog : δ*(Real.log m₀ - Real.log (m₀-3*(n:ℝ))) ≤ a/(32*A))
    (hgood : ∀ z, ¬stop z → z.index < n → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      ∃ D > 0, ∀ e ∈ z.graph, (1-δ)*D ≤ ((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ) ≤ (1+δ)*D) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => ∃ v∈V, z.index ≤ n ∧ a ≤ |(degree z.graph v:ℝ)/p z.index-(degree s.graph v:ℝ)|)
      n s ≤ 2*(V.card:ℝ)*Real.exp (-(p n)*a^2/(144*A)) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let P (v : ℕ) (z : TrackingState) := z.index ≤ n ∧ a ≤ |(degree z.graph v:ℝ)/p z.index-(degree s.graph v:ℝ)|
  have h := trackingHit_union V T ∅ (fun z => stop z ∨ n ≤ z.index) P n s
  apply h.trans
  have hB := Finset.sum_le_sum (fun v hv => normalized_degree_hit_exponential T v stop m₀ δ a A n s
    hnodup hm₀ hm h0 hδ hδ' ha hA (hInit v hv) hδlog hgood)
  apply hB.trans_eq
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

end JSP960.BookPrivateCavity

