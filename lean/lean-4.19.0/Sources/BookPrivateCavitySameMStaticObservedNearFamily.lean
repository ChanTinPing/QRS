module


public import BookPrivateCavitySameMStaticObservedKeepLoss
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem tinyCodegreeCap_reverse (n : ℝ) (hn : 1≤n) {j L : ℕ} (h : j≤L) :
    tinyCodegreeCap n L≤tinyCodegreeCap n j := by
  unfold tinyCodegreeCap
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le hn
  gcongr

theorem actualStaticFullKeep_lower_short {k : ℕ} (G : StaticParityGraphType V k)
    {j L : ℕ} (hj : j≤L) (hG : actualStaticFullKeep L G=true) :
    ordinaryShortCycleBad (Finset.Icc 3 (2*j+2)) ((Fintype.card V:ℝ)^(1/16:ℝ))
      (staticGlobalDegreeCap (Fintype.card V)) G=false := by
  classical
  cases hJ : ordinaryShortCycleBad (Finset.Icc 3 (2*j+2)) ((Fintype.card V:ℝ)^(1/16:ℝ))
      (staticGlobalDegreeCap (Fintype.card V)) G
  · rfl
  · obtain ⟨i,hi,hb⟩ := of_decide_eq_true hJ
    have hsub : i∈Finset.Icc 3 (2*L+2) := by
      have h' := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨h'.1,by omega⟩
    exact False.elim (of_decide_eq_false (actualStaticFullKeep_spec L G hG).2.2.2.2 ⟨i,hsub,hb⟩)

theorem actualStaticFullKeep_lower_codegree {k : ℕ} (G : StaticParityGraphType V k)
    {j L : ℕ} (hj : j≤L) (hN : (1:ℝ)≤Fintype.card V) (hG : actualStaticFullKeep L G=true) :
    ∀ u v,u≠v→(Finset.univ.filter (fun z=>G.1 u z=true ∧ G.1 v z=true)).card≤tinyCodegreeCap (Fintype.card V) j := by
  exact fun u v huv => ((actualStaticFullKeep_spec L G hG).2.2.2.1 u v huv).trans
    (tinyCodegreeCap_reverse _ hN hj)

set_option maxHeartbeats 500000 in
theorem actualStaticFullKeep_near_family
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop)
    (P : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ)
    (hP : ∀ i G,0≤P i G) (hMass : ∀ i,∑ G,P i G≤1)
    (L j : ℕ) (hJ : 3≤j) (hJL : j≤L) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ i in atTop,
      let n : ℝ := Fintype.card (W i)
      staticCommonGatedMoment (P i) (actualStaticFullKeep L) (fun G=>physicalNearDuplicates G.1 (physicalColorCenter G.1) j)/
        (n^2*Real.sqrt n) ≤C*n^(-3/8:ℝ) ∧
      staticCommonGatedMoment (P i) (actualStaticFullKeep L) (fun G=>physicalStaleChordCount G.1 j)/
        (n^2*Real.sqrt n) ≤C*n^(-3/8:ℝ) := by
  classical
  let kept (i : ℕ) (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) :=
    decide (1≤(Fintype.card (W i):ℝ)) && actualStaticFullKeep L G
  obtain ⟨C,hC,hE⟩ := actualStatic_near_geometry_eventually hInf P hP hMass kept j hJ
    (fun _ G hG=>(actualStaticFullKeep_spec L G (Bool.and_eq_true_iff.mp hG).2).2.1)
    (fun _ G hG=>actualStaticFullKeep_lower_codegree G hJL (of_decide_eq_true (Bool.and_eq_true_iff.mp hG).1)
      (Bool.and_eq_true_iff.mp hG).2)
    (fun _ G hG=>actualStaticFullKeep_lower_short G hJL (Bool.and_eq_true_iff.mp hG).2)
  refine ⟨C,hC,?_⟩
  filter_upwards [hE,hInf.eventually_ge_atTop (1:ℝ)] with i hEi hi
  have he : kept i=actualStaticFullKeep L := by
    funext G
    change (decide (1≤(Fintype.card (W i):ℝ)) && actualStaticFullKeep L G)=actualStaticFullKeep L G
    rw [decide_eq_true hi,Bool.true_and]
  rw [he] at hEi
  exact hEi

end JSP960.BookPrivateCavity.SameM

