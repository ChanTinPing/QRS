module

public import BookPrivateCavitySameMStaticPositiveQueryRelativeAdapter
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
set_option maxHeartbeats 550000 in
theorem actualPositivePath_moment_from_T4
    (A : Ω→V→V→Bool) (hSym : ∀ ω x y,A ω x y=A ω y x)
    (P : Ω→ℝ) (hP : ∀ ω,0≤P ω) (hMass : ∑ ω,P ω=1)
    (L : ℕ) (hL : 0<L) (hV : L+3≤Fintype.card V)
    (b η : ℝ) (hb : 0≤b) (hb' : b≤1) (hη : 0≤η) (hη' : η≤1)
    (hOne : ∀ f : PositivePathVertex L↪V, (1-η)*(b^(2*L+1)*(Fintype.card V:ℝ)^(-(2*L+1:ℕ)/2:ℝ))
      ≤weightedTest P (fun ω=>positiveHostHit (A ω) (physicalPathEmbeddingEdges f (.inl false))))
    (hUp : boundedPositiveTerminalUpper A P (2*L+1) b η) :
    let n : ℝ := Fintype.card V
    let U := PositivePathVertex L
    letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
    finiteWeightedMean P (fun x=>((Fintype.card (staticLabelledAlternatingPath (A x) L):ℝ)/n^(5/2:ℝ)-b^(2*L+1))^2) ≤
      (b^(2*L+1))^2*(3*η+2*((L:ℝ)+3)^2/n)+
        (Fintype.card (@ExactPositiveOverlapChart U U):ℝ)*2*n^(-1/2:ℝ) := by
  have hV₀ : 0<Fintype.card V := by omega
  refine actualPositivePath_moment_from_relatives A hSym P hP hMass L hL hV b η 2 hb hη hη' (by norm_num) ?_ ?_ ?_
  · intro f
    simp_rw [positivePath_query_iff_actual_edge_test _ (hSym _) f (.inl false)]
    exact hOne f
  · intro f g h
    exact positivePath_disjoint_upper_by_terminal_templates A hSym P b η hUp f g h
  · intro H hH hRank hDeg
    exact boundedPositiveTerminalUpper_coarse A P (2*L+1) b η hb hb' hη hη' hV₀ hUp H
      (by omega) hRank hDeg

set_option maxHeartbeats 550000 in
theorem actualPositiveChord_moment_from_T4
    (A : Ω→V→V→Bool) (hSym : ∀ ω x y,A ω x y=A ω y x)
    (P : Ω→ℝ) (hP : ∀ ω,0≤P ω) (hMass : ∑ ω,P ω=1)
    (L : ℕ) (hL : 0<L) (hV : L+4≤Fintype.card V)
    (b η : ℝ) (hb : 0≤b) (hb' : b≤1) (hη : 0≤η) (hη' : η≤1)
    (hOne : ∀ f : PositiveChordVertex L↪V, (1-η)*(b^(2*L+3)*(Fintype.card V:ℝ)^(-(2*L+3:ℕ)/2:ℝ))
      ≤weightedTest P (fun ω=>positiveHostHit (A ω) (physicalChordEmbeddingEdges f (.inl false))))
    (hUp : boundedPositiveTerminalUpper A P (2*L+3) b η) :
    let n : ℝ := Fintype.card V
    let U := PositiveChordVertex L
    letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
    finiteWeightedMean P (fun x=>((Fintype.card (staticLabelledAlternatingFreshChord (A x) L):ℝ)/n^(5/2:ℝ)-b^(2*L+3))^2) ≤
      (b^(2*L+3))^2*(3*η+2*((L:ℝ)+4)^2/n)+
        (Fintype.card (@ExactPositiveOverlapChart U U):ℝ)*2*n^(-1/2:ℝ) := by
  have hV₀ : 0<Fintype.card V := by omega
  refine actualPositiveChord_moment_from_relatives A hSym P hP hMass L hL hV b η 2 hb hη hη' (by norm_num) ?_ ?_ ?_
  · intro f
    simp_rw [positiveChord_query_iff_actual_edge_test _ (hSym _) f (.inl false)]
    exact hOne f
  · intro f g h
    exact positiveChord_disjoint_upper_by_terminal_templates A hSym P hL b η hUp f g h
  · intro H hH hRank hDeg
    exact boundedPositiveTerminalUpper_coarse A P (2*L+3) b η hb hb' hη hη' hV₀ hUp H
      (by omega) hRank hDeg

end JSP960.BookPrivateCavity.SameM
