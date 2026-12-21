module

public import BookPrivateCavitySameMStaticObservedCertificate
public import BookPrivateCavitySameMStaticRowMaskAverage
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def parityGraphOutside {k : ℕ} (G : StaticParityGraphType V k) : V→V→Bool :=
  outsideGraphOfSet (decodedExterior G.1 G.2.1)

theorem parityGraphOutside_sym {k : ℕ} (G : StaticParityGraphType V k) (x y : V) :
    parityGraphOutside G x y=parityGraphOutside G y x :=
  outsideGraphOfSet_symm _ x y

theorem parityGraphOutside_loop {k : ℕ} (G : StaticParityGraphType V k) (x : V) :
    parityGraphOutside G x x=false := by
  change decide (Sym2.mk (x,x)∈decodedExterior G.1 G.2.1)=false
  exact decide_eq_false (fun h=>decodedExterior_loopless G.1 G.2.1 _ h (Sym2.mk_isDiag_iff.mpr rfl))

theorem staticCappedKey_cappedRows {k : ℕ} (hk : k<2) (d : ℕ) (G : StaticParityGraphType V k)
    (b : Sym2 V→Bool) (hCap : (staticCappedKey d (G,b)).2.2.2.2=true) :
    decodedRootRows G.1∈cappedRowStates (parityGraphObsExterior G b) (decodedRootBridge G.1) d
      (actualGraphRowParity k (decodedRootBridge G.1)) := by
  classical
  have hd : staticDegreeCap d G := of_decide_eq_true hCap
  let X := decodedRootRows G.1
  let E := decodedExterior G.1 G.2.1
  let uv := decodedRootBridge G.1
  have hNo := decodedExterior_loopless G.1 G.2.1
  have hG : pinnedTwoRowGraph E X.1 X.2 uv=G.1 :=
    pinnedRows_decode_full_graph G.1 G.2.1 G.2.2.1
  have hTri := (pinned_two_row_triangle_free_iff E X.1 X.2 uv hNo).mp (hG.symm ▸ G.2.2.2.1)
  have hF : parityGraphObsExterior G b⊆E := by
    unfold parityGraphObsExterior
    rw [actualFrozenOutside_eq_filter]
    exact Finset.filter_subset _ _
  have hDeg (c : Bool) : (rowChoice X.1 X.2 c).card≤d ∧
      (rowChoice X.1 X.2 c).card%2=actualGraphRowParity k uv := by
    have hd' := hd c
    have hp := G.2.2.2.2 (Sum.inr c)
    change graphVertexDeg G.1 (Sum.inr c)≤d+(if uv then 1 else 0) at hd'
    rw [←hG,pinnedRows_degree_root] at hd' hp
    have h := actualGraphRowParity_add_bridge k hk uv
    have hr : actualGraphRowParity k uv<2 := Nat.mod_lt _ (by decide)
    exact ⟨by omega,by omega⟩
  change X∈cappedRowStates (parityGraphObsExterior G b) uv d (actualGraphRowParity k uv)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨?_,hTri.2.2⟩,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr (fun e he hf=>(Finset.disjoint_left.mp hTri.2.1) (hF he) hf)
  · exact (hDeg true).1
  · exact (hDeg false).1
  · exact (hDeg true).2
  · exact (hDeg false).2


noncomputable def trueRowSusceptibility {k : ℕ} (G : StaticParityGraphType V k) : ℝ :=
  restrictedComponentSquareMass (rowExclusiveSupport (decodedRootRows G.1))
    (rowXorComp (parityGraphOutside G) (decodedRootRows G.1)
      (parityGraphOutside_sym G) (parityGraphOutside_loop G))

theorem staticActualCommonSusceptibilityMoment {k : ℕ} (hk : k<2) (d s K : ℕ) (uv : Bool)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1) (hSmall : ((2*s*K:ℕ):ℝ)*q+ε≤1/2)
    (keptGraph : StaticParityGraphType V k→Bool)
    (goodMask : StaticParityGraphType V k→(Sym2 V→Bool)→Bool)
    (hUV : ∀ G,keptGraph G=true → decodedRootBridge G.1=uv)
    (hNo : ∀ G,keptGraph G=true → ∀ x w,
      IsHostWalkFrom (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1)) (K+1) x w → ¬w.Nodup)
    (hGood : ∀ G,keptGraph G=true →
      weightedTest (maskWeight q) (fun b=> !(goodMask G b))≤ε)
    (hReady : ∀ G b,keptGraph G=true → goodMask G b=true →
      Nonempty (StaticObservationCertificate k d (staticCappedKey d (G,b))))
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 1≤Fintype.card V) :
    (∑ G, if keptGraph G then
      min (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)) *
      (trueRowSusceptibility G)^s else 0)≤2*observedForestMomentBound V s := by
  classical
  let R := {G : StaticParityGraphType V k // keptGraph G=true}
  letI : Fintype R := Subtype.fintype _
  let Q (G : StaticParityGraphType V k) := uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)
  let mass (G : StaticParityGraphType V k) := min (P G) (Q G)
  let H (G : StaticParityGraphType V k) := (trueRowSusceptibility G)^s
  let kept (x : StaticParityGraphType V k × (Sym2 V→Bool)) := keptGraph x.1 && goodMask x.1 x.2
  have haveCert (x : StaticParityGraphType V k × (Sym2 V→Bool)) (hx : kept x=true) :
      Nonempty (StaticObservationCertificate k d (staticCappedKey d x)) := by
    have ha := Bool.and_eq_true_iff.mp hx
    exact hReady x.1 x.2 ha.1 ha.2
  have hAll := staticActualCommonCoverMoment hk d s (2*s*K) P hP hMass q hq hq' kept haveCert
    hZ hdLo hdHi hN
  have hMass' (G : R) : 0≤mass G.1 :=
    le_min (hP _) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  have hCap (G : R) (b : Sym2 V→Bool) (hb : goodMask G.1 b=true) :
      decodedRootRows G.1.1∈cappedRowStates (fullExposedEdges (parityGraphOutside G.1)
        (parityGraphOutside_sym G.1) b) uv d (actualGraphRowParity k uv) := by
    have HC := (Classical.choice (hReady G.1 b G.2 hb)).cap
    have h := staticCappedKey_cappedRows hk d G.1 b HC
    rw [hUV G.1 G.2] at h
    exact h
  have hFirst := row_susceptibility_mask_average
    (G:=R) (fun g=>parityGraphOutside g.1) (fun g=>decodedRootRows g.1.1)
    (fun g=>parityGraphOutside_sym g.1) (fun g=>parityGraphOutside_loop g.1)
    s K d (actualGraphRowParity k uv) (fun _=>uv) (fun g=>hNo g.1 g.2)
    (fun g=>mass g.1) hMass' q ε hq hq' hSmall (fun g=>goodMask g.1)
    (fun g=>hGood g.1 g.2) hCap
  change (∑ G, if keptGraph G then mass G*H G else 0)≤_
  rw [←Finset.sum_filter]
  rw [Finset.sum_subtype (p:=fun G=>keptGraph G=true) _ (fun G=>by simp) (fun G=>mass G*H G)]
  refine hFirst.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans (le_of_eq ?_) hAll
  change
    (∑ g : R,mass g.1*(∑ b,maskWeight q b*(if goodMask g.1 b then
      ((frozenMarkedCover (parityGraphObsExterior g.1 b) s (2*s*K) uv d
        (actualGraphRowParity k uv) (decodedRootRows g.1.1)).card:ℝ) else 0)))=
    ∑ g, mass g*(∑ b,maskWeight q b*(if kept (g,b) then staticObservedCoverScore k d s (2*s*K) (g,b) else 0))
  let score (g : StaticParityGraphType V k) := mass g*(∑ b,maskWeight q b*(if goodMask g b then
      ((frozenMarkedCover (parityGraphObsExterior g b) s (2*s*K) uv d
        (actualGraphRowParity k uv) (decodedRootRows g.1)).card:ℝ) else 0))
  change (∑ g : R,score g.1)=_
  rw [←Finset.sum_subtype (p:=fun g=>keptGraph g=true)
    (Finset.univ.filter (fun g=>keptGraph g=true)) (fun g=>by simp) score]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  cases hg : keptGraph g
  · simp [hg,kept]
  · simp only [hg,if_true,score]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    simp only [kept,hg,Bool.true_and,staticObservedCoverScore,staticCappedKey,score]
    rw [hUV g hg]


theorem staticCommonSusceptibility_markov {k : ℕ} (s : ℕ)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G)
    (keptGraph : StaticParityGraphType V k→Bool) (T B : ℝ) (hT : 0<T)
    (hMoment : (∑ G, if keptGraph G then
      min (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)) *
      (trueRowSusceptibility G)^s else 0)≤B) :
    (∑ G, if keptGraph G && decide (T≤trueRowSusceptibility G) then
       min (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)) else 0)≤B/T^s := by
  classical
  apply (le_div_iff₀ (pow_pos hT s)).mpr
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (fun G _=>?_)) hMoment
  have hMass : 0≤min (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)) :=
    le_min (hP _) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  cases hg : keptGraph G
  · simp [hg]
  · simp only [hg,Bool.true_and,if_true]
    split
    · rename_i ht
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le (of_decide_eq_true ht) s) hMass
    · simp only [zero_mul]
      by_cases ht : T≤trueRowSusceptibility G
      · exact mul_nonneg hMass (pow_nonneg (hT.le.trans ht) _)
      · have hnn : 0≤trueRowSusceptibility G := by
          unfold trueRowSusceptibility restrictedComponentSquareMass
          positivity
        exact mul_nonneg hMass (pow_nonneg hnn _)

end JSP960.BookPrivateCavity.SameM
