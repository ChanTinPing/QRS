module


public import BookPrivateCavitySameMStaticObservedNearEndpoint
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def actualStaticFormalCodegreeCap {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k) : Bool := by
  classical
  exact decide (∀ u v,u≠v→
    (Finset.univ.filter (fun z=>G.1 u z=true ∧ G.1 v z=true)).card≤tinyCodegreeCap (Fintype.card V) L)

noncomputable def actualStaticFullKeep {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k) : Bool :=
  actualStaticGoodGeometry G &&
    (!staticAnyLargeComponent ((Fintype.card V:ℝ)^(1/64:ℝ)) G &&
      (actualStaticFormalCodegreeCap L G &&
        !ordinaryShortCycleBad (Finset.Icc 3 (2*L+2)) ((Fintype.card V:ℝ)^(1/16:ℝ))
          (staticGlobalDegreeCap (Fintype.card V)) G))

theorem actualStaticFullKeep_spec {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k)
    (hg : actualStaticFullKeep L G=true) :
    actualStaticGoodGeometry G=true ∧ StaticGlobalMainGate G ∧
    staticAnyLargeComponent ((Fintype.card V:ℝ)^(1/64:ℝ)) G=false ∧
    (∀ u v,u≠v→(Finset.univ.filter (fun z=>G.1 u z=true ∧ G.1 v z=true)).card≤tinyCodegreeCap (Fintype.card V) L) ∧
    ordinaryShortCycleBad (Finset.Icc 3 (2*L+2)) ((Fintype.card V:ℝ)^(1/16:ℝ))
      (staticGlobalDegreeCap (Fintype.card V)) G=false := by
  classical
  have hGeom := (Bool.and_eq_true_iff.mp hg).1
  have hMain : StaticGlobalMainGate G := of_decide_eq_true (Bool.and_eq_true_iff.mp hGeom).1
  have hBig := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).2).1
  have hTail := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).2).2
  exact ⟨hGeom,hMain,(by simpa only [Bool.not_eq_true'] using hBig), of_decide_eq_true (Bool.and_eq_true_iff.mp hTail).1,
    (by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp hTail).2)⟩

theorem actualStaticFullKeep_mass_loss {k : ℕ} (L : ℕ)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) :
    weightedTest (staticCommonMass P) (fun G => !actualStaticFullKeep L G) ≤
      weightedTest (staticCommonMass P) (fun G => !actualStaticGoodGeometry G) +
      weightedTest (staticCommonMass P) (fun G => actualStaticGoodGeometry G &&
        staticAnyLargeComponent ((Fintype.card V:ℝ)^(1/64:ℝ)) G) +
      weightedTest P (fun G => !actualStaticFormalCodegreeCap L G) +
      weightedTest P (ordinaryShortCycleBad (Finset.Icc 3 (2*L+2))
        ((Fintype.card V:ℝ)^(1/16:ℝ)) (staticGlobalDegreeCap (Fintype.card V))) := by
  classical
  unfold weightedTest
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G _
  let a := actualStaticGoodGeometry G
  let b := staticAnyLargeComponent ((Fintype.card V:ℝ)^(1/64:ℝ)) G
  let c := actualStaticFormalCodegreeCap L G
  let d := ordinaryShortCycleBad (Finset.Icc 3 (2*L+2))
    ((Fintype.card V:ℝ)^(1/16:ℝ)) (staticGlobalDegreeCap (Fintype.card V)) G
  let X := staticCommonMass P G
  let Y := P G
  have hx : 0≤X := le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  have hxy : X≤Y := min_le_left _ _
  have hy : 0≤Y := hP G
  change (if !(a && (!b && (c && !d))) then X else 0) ≤
    (if !a then X else 0)+(if a&&b then X else 0)+(if !c then Y else 0)+(if d then Y else 0)
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> linarith

omit [DecidableEq V] in
theorem codegree_sum_eq_card (A : V→V→Bool) (u v : V) :
    (∑ z,(if A u z then (1:ℝ) else 0)*(if A v z then 1 else 0))=
      ((Finset.univ.filter (fun z=>A u z=true ∧ A v z=true)).card:ℝ) := by
  classical
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro z _
  cases A u z <;> cases A v z <;> simp

theorem actualStaticFullKeep_cross {k : ℕ} (hk : k<2) (L : ℕ) (hL : 3≤L)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hTot : ∑ G,P G≤1)
    (hn : 2≤(Fintype.card V:ℝ)) (hn₂ : 2≤(Fintype.card V:ℝ)^(1/16:ℝ)) :
    let n : ℝ := Fintype.card V
    staticCommonGatedMoment P (actualStaticFullKeep L) (fun G =>
      |physicalCrossTotal G.1 (physicalColorCenter G.1) (staticActualComp G)|)/(n^2*Real.sqrt n) ≤116*n^(-1/64:ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  apply staticCrossTotal_visible_rate hk n hn hn₂ rfl P hP hTot (actualStaticFullKeep L)
  · intro G hg
    exact (actualStaticFullKeep_spec L G hg).1
  · intro G hg u v huv
    have hD := (actualStaticFullKeep_spec L G hg).2.2.2.1 u v huv
    rw [codegree_sum_eq_card]
    refine (show _≤(tinyCodegreeCap n L:ℝ) by exact_mod_cast hD).trans ?_
    let α : ℝ := 1/(16*(3*(L:ℝ)+1))
    refine (show (tinyCodegreeCap n L:ℝ)≤n^α from Nat.floor_le (by positivity)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    dsimp [α]
    apply (div_le_iff₀ (by positivity)).mpr
    have hLr : (3:ℝ)≤L := by exact_mod_cast hL
    linarith
  · intro G hg
    exact (actualStaticFullKeep_spec L G hg).2.2.1

end JSP960.BookPrivateCavity.SameM

