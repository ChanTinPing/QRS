module

public import BookPrivateCavitySameMStaticObservedNumerics
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir Filter
open scoped Topology BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def staticCommonMass {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (G : StaticParityGraphType V k) : ℝ :=
  min (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G))

/-- Both bridge parities are bounded under the same unconditional fixed-M
completion law. Only the event in the expectation is partitioned. -/
theorem actualStaticHost_bad_susceptibility {k : ℕ} (hk : k<2) (d r : ℕ)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hNo : ∀ G,keptGraph G=true → ∀ x w,
      IsHostWalkFrom (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1))
        (logForestCut (Fintype.card V)+1) x w → ¬w.Nodup)
    (hHost : ∀ G,keptGraph G=true → StaticActualHostRegime d r G)
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : ((2*384*logForestCut (Fintype.card V):ℕ):ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    weightedTest (staticCommonMass P) (fun G=>keptGraph G &&
      decide (staticSusceptibilityThreshold (Fintype.card V)≤trueRowSusceptibility G))≤
      4*(200*Real.exp 4)*forestMomentConst 384*(Fintype.card V:ℝ)^(-3:ℝ) := by
  classical
  let n := (Fintype.card V:ℝ)
  let T := staticSusceptibilityThreshold n
  let B := observedForestMomentBound V 384
  have hn : 0<n := by change (0:ℝ)<(Fintype.card V:ℝ); exact_mod_cast (show 0<Fintype.card V by omega)
  let kr (uv : Bool) (G : StaticParityGraphType V k) :=
    keptGraph G && decide (decodedRootBridge G.1=uv)
  have hKept (uv : Bool) (G : StaticParityGraphType V k) (h : kr uv G=true) :
      keptGraph G=true ∧ decodedRootBridge G.1=uv := by
    have hh := Bool.and_eq_true_iff.mp h
    exact ⟨hh.1,of_decide_eq_true hh.2⟩
  have hb (uv : Bool) : weightedTest (staticCommonMass P)
      (fun G=>kr uv G && decide (T≤trueRowSusceptibility G))≤2*B/T^384 := by
    apply staticCommonSusceptibility_markov 384 P hP (kr uv) T (2*B) (staticSusceptibilityThreshold_pos n hn)
    exact actualStaticHost_common_susceptibility hk d r 384 (logForestCut n) uv P hP hMass (kr uv)
      (fun G hg=>(hKept uv G hg).2) (fun G hg=>hNo G (hKept uv G hg).1)
      (fun G hg=>hHost G (hKept uv G hg).1) hCrops hd hZ hdLo hdHi hN hSharp hSmall
  change weightedTest (staticCommonMass P) (fun G=>keptGraph G && decide (T≤trueRowSusceptibility G))≤_
  have hSplit :
    weightedTest (staticCommonMass P) (fun G=>keptGraph G && decide (T≤trueRowSusceptibility G)) =
      weightedTest (staticCommonMass P) (fun G=>kr false G && decide (T≤trueRowSusceptibility G)) +
      weightedTest (staticCommonMass P) (fun G=>kr true G && decide (T≤trueRowSusceptibility G)) := by
    unfold weightedTest
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro G _
    cases hg : decodedRootBridge G.1 <;> simp [kr,hg]
  rw [hSplit]
  have h := add_le_add (hb false) (hb true)
  refine h.trans_eq ?_
  unfold B observedForestMomentBound
  change 2*((200*Real.exp 4)*forestMomentConst 384*n.sqrt^384)/T^384+
      2*((200*Real.exp 4)*forestMomentConst 384*n.sqrt^384)/T^384 = _
  change _=4*(200*Real.exp 4)*forestMomentConst 384*n^(-3:ℝ)
  have hh := static_susceptibility_markov_power n hn
  change n.sqrt^384/T^384=n^(-3:ℝ) at hh
  rw [←hh]
  ring


theorem common_susceptibility_union_budget {G E : Type*} [Fintype G]
    (common : G→ℝ) (hM : ∀ G,0≤common G) (roots : Finset E) (bad : E→G→Bool)
    (n C : ℝ) (hn : 0<n) (hC : 0≤C) (hRoot : (roots.card:ℝ)≤n^2)
    (hEach : ∀ e∈roots,weightedTest common (bad e)≤C*n^(-3:ℝ)) :
    weightedTest common (fun G=>decide (∃ e∈roots,bad e G=true))≤C/n := by
  refine (weightedTest_union_bound common hM roots bad).trans ?_
  refine (Finset.sum_le_sum hEach).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_right hRoot (mul_nonneg hC (Real.rpow_nonneg hn.le (-3:ℝ)))
  refine h.trans_eq ?_
  rw [show (-3:ℝ)=-(3:ℝ) by norm_num,Real.rpow_neg hn.le]
  rw [show n^(3:ℝ)=n^(3:ℕ) from Real.rpow_natCast n 3]
  field_simp [hn.ne']
  ring

end JSP960.BookPrivateCavity.SameM
