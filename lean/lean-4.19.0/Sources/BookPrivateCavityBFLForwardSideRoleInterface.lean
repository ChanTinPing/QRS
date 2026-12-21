module

public import BookPrivateCavityBFLForwardSideRoleCovariance
public import RemovalTerminalLawEarlyTrackingBFLSignedTriangle
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

theorem side_forward_box_to_absolute (n : ℕ) (a S x : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (hS : 0≤S)
    (hl : (1-a)^n*S≤x) (hu : x≤(1+a)^n*S) :
    |x-S|≤((2:ℝ)^n-1)*a*S := by
  have hZ : 0≤1-a := sub_nonneg.mpr ha1
  have hA : (1:ℝ)≤(1+a) := by linarith
  have hU : ∀ m : ℕ, (1+a)^m≤1+((2:ℝ)^m-1)*a := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have H : (1+a)^m≤(2:ℝ)^m := pow_le_pow_left₀ (by positivity) (by linarith) _
      have K := mul_le_mul_of_nonneg_left H ha
      rw [pow_succ,pow_succ]
      linarith only [ih,K]
  have hL : ∀ m : ℕ, 1-((2:ℝ)^m-1)*a≤(1-a)^m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have H : (1-a)^m≤(2:ℝ)^m := pow_le_pow_left₀ hZ (by linarith) _
      have K := mul_le_mul_of_nonneg_left H ha
      rw [pow_succ,pow_succ]
      linarith only [ih,K]
  apply abs_le.mpr
  have hLow := (mul_le_mul_of_nonneg_right (hL n) hS).trans hl
  have hUp := hu.trans (mul_le_mul_of_nonneg_right (hU n) hS)
  constructor <;> linarith only [hLow,hUp]

/-- Serializable geometric interface used to connect the side chart,
its actual role mean, and appending a triangle on its terminal edge. -/
structure BFLSideRoleGeometry (P U : LadderState) (I : Finset ℕ) (σ : ℕ→ℕ) where
  bound : ∀ i≤P.last,σ i≤U.last
  injective : Set.InjOn σ ↑(Finset.range (P.last+1))
  root0 : σ 0=0
  root1 : σ 1=1
  rootImage : (Finset.range (P.last+1)).image σ=I
  edges : P.edges.image (fun e => (σ e.1,σ e.2)) =
      U.edges.filter (fun e => e.1∈I ∧ e.2∈I)

theorem exceptional_side_role_geometry (s t u : LadderState) (k : ℕ)
    (w : List LadderLetter) (hs : LadderGood s)
    (h : ladderRun s (.escape :: .one :: .one :: .one :: List.replicate k .zero)=some t)
    (hw : ladderRun t w=some u) :
    BFLSideRoleGeometry (exceptionalRoleProxy s) u (exceptionalRoleRoots s.last k)
      (exceptionalRoleTargetLabel s.last k) := by
  let P := exceptionalRoleProxy s
  let σ := exceptionalRoleTargetLabel s.last k
  have ht := (ladderRun_good_count _ _ _ hs h).1
  have hL := (ladderRun_good_count _ _ _ hs h).2.1
  have huL := (ladderRun_good_count _ _ _ ht hw).2.1
  simp only [List.length_cons,List.length_replicate] at hL
  have hb : ∀ i≤P.last,σ i≤u.last := by
    intro i _
    unfold σ exceptionalRoleTargetLabel
    split <;> (try split) <;> omega
  exact ⟨hb,exceptional_role_target_label_injective _ _,by simp [exceptionalRoleTargetLabel],
    by simp [exceptionalRoleTargetLabel,hs.1],exceptional_role_target_label_image _ _,
    (exceptionalRoleProxy_edge_map s hs k).trans
      (exceptional_role_root_edges_whole_suffix s t u k w hs h hw).symm⟩

theorem regular_side_role_geometry (s t u v : LadderState) (c : LadderLetter) (k : ℕ)
    (w : List LadderLetter) (hs : LadderGood s) (hStep : ladderStep s c=some t)
    (h : ladderRun t (.one :: List.replicate k .zero)=some u)
    (hw : ladderRun u w=some v) :
    BFLSideRoleGeometry (regularRoleProxy s) v (regularRoleRoots s.last k)
      (regularRoleTargetLabel s.last k) := by
  let P := regularRoleProxy s
  let σ := regularRoleTargetLabel s.last k
  have ht := ladderStep_good_count _ _ _ hs hStep
  have hu := (ladderRun_good_count _ _ _ ht.1 h).1
  have hL := (ladderRun_good_count _ _ _ ht.1 h).2.1
  have hvL := (ladderRun_good_count _ _ _ hu hw).2.1
  simp only [List.length_cons,List.length_replicate] at hL
  have hLt := ht.2.1
  have hb : ∀ i≤P.last,σ i≤v.last := by
    intro i _
    unfold σ regularRoleTargetLabel
    split <;> omega
  exact ⟨hb,regularRole_target_label_injective _ _,by simp [regularRoleTargetLabel],
    by simp [regularRoleTargetLabel,hs.1],regularRole_target_label_image _ _,
    (regularRoleProxy_edge_map s hs k).trans
      (regular_role_root_edges_whole_suffix s t u v c k w hs hStep h hw).symm⟩

theorem actual_side_proxy_last_edge_triangle_error {N : ℕ}
    (P : LadderState) (hP : LadderGood P) (e : ℕ) (he : (e,P.last)∈P.edges)
    (a b : Fin N) (T : Finset Offer) (g : Graph)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N)
    (hg : ∀ ed∈g,ed.1<ed.2)
    (hNext : e=P.last-1) :
    let U := ladderAppend P (some e);
    let B := (bflRootedCopies P hP.1 N a b g:ℝ);
    let R := bflRoleNumerator P hP.1 N a b T g (e,P.last);
    let W := (bflRootedCopies U (by have := hP.1; change 1≤P.last+1; omega) N a b g:ℝ);
    ladderStep P .one=some U ∧ W≤R ∧ R≤W+(P.last+1)*B := by
  dsimp only
  exact ⟨by rw [hNext]; rfl,bflRole_append_triangle_error P hP N a b T g hT hg e he⟩

end JSP960.BookPrivateCavity

