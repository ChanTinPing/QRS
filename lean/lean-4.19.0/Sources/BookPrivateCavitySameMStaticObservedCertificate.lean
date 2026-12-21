module

public import BookPrivateCavitySameMStaticObservedKey
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def staticKeyFibre {k : ℕ} (d : ℕ) (key : StaticCappedKey V) :
    Finset (StaticParityGraphType V k × (Sym2 V→Bool)) := by
  classical
  exact Finset.univ.filter (fun x=>staticCappedKey d x=key)

theorem staticCappedKey_fibre_sum {k : ℕ} (hk : k<2) (d : ℕ)
    (b : Sym2 V→Bool) (m : Fin (Fintype.card (Sym2 (V⊕Bool))+1)) (uv : Bool)
    (F : Finset (Sym2 V)) (hm : (if uv then 1 else 0)≤m.val)
    (w : (V⊕Bool→V⊕Bool→Bool)→ℝ) :
    (∑ x ∈ staticKeyFibre (k:=k) d (b,(m,(uv,(F,true)))),w x.1.1)=
      ∑ G∈physicalObservationGraphs F b (actualGraphOutsideParity V k) uv
        (m.val-(if uv then 1 else 0)) d (actualGraphRowParity k uv),w G := by
  classical
  let K := (b,(m,(uv,(F,true))))
  let U := Finset.univ.filter (fun x : StaticParityGraphType V k × (Sym2 V→Bool)=>staticCappedKey d x=K)
  let L := physicalObservationGraphs F b (actualGraphOutsideParity V k) uv
        (m.val-(if uv then 1 else 0)) d (actualGraphRowParity k uv)
  change (∑ x∈U,w x.1.1)=∑ G∈L,w G
  have hGet (x) (hx : x∈U) := (staticCappedKey_eq_good_fibre hk d x b m uv F hm).mp (Finset.mem_filter.mp hx).2
  refine Finset.sum_bij (fun x _=>x.1.1) (fun x hx=>?_) ?_ ?_ (fun _ _=>rfl)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hGet x hx).2⟩
  · intro x hx y hy he
    exact Prod.ext (Subtype.ext he) ((hGet x hx).1.trans (hGet y hy).1.symm)
  · intro G hG
    have hp : physicalCappedObservation F b (actualGraphOutsideParity V k) uv
        (m.val-(if uv then 1 else 0)) d (actualGraphRowParity k uv) G :=
      (Finset.mem_filter.mp hG).2
    let x : StaticParityGraphType V k × (Sym2 V→Bool) :=
      (⟨G,physicalCappedObservation_staticParity hk b F _ d uv G hp⟩,b)
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    exact (staticCappedKey_eq_good_fibre hk d x b m uv F hm).mpr ⟨rfl,hp⟩


structure StaticObservationCertificate (k d : ℕ) (key : StaticCappedKey V) where
  A : V→V→Bool
  sym : ∀ x y,A x y=A y x
  Base : RowState V
  r : ℕ
  cap : key.2.2.2.2=true
  bridgeFits : (if key.2.2.1 then 1 else 0)≤key.2.1.val
  exterior : fullExposedEdges A sym key.1=key.2.2.2.1
  budget : exactOutsideFullBudget A sym key.1 Base =
    key.2.1.val-(if key.2.2.1 then 1 else 0)
  data : StaticExteriorInput A sym key.1 Base (actualGraphOutsideParity V k) d
  parity : ∀ S T : RowState V,rowPairEligible d S T →
    actualCropParityBounds A sym key.1 Base S T (actualGraphOutsideParity V k)
  degree : ∀ x,degreeReal A x≤d
  room : r+1+d*d+3*d≤Fintype.card V
  roomLower : (1/5:ℝ)*(d:ℝ)^2≤r
  budgetLower : 2*d≤exactOutsideFullBudget A sym key.1 Base

noncomputable def observedForestMomentBound (V : Type*) [Fintype V] (s : ℕ) : ℝ :=
  (200*Real.exp 4)*forestMomentConst s*(Real.sqrt (Fintype.card V))^s

omit [DecidableEq V] in
theorem observedForestMomentBound_nonneg (s : ℕ) : 0≤observedForestMomentBound V s := by
  unfold observedForestMomentBound forestMomentConst
  apply mul_nonneg _ (pow_nonneg (Real.sqrt_nonneg _) _)
  apply mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun i _=>forest_profile_tsum_nonneg i _ _)

noncomputable def staticObservedCoverScore (k d s K : ℕ)
    (x : StaticParityGraphType V k × (Sym2 V→Bool)) : ℝ :=
  ((frozenMarkedCover (staticCappedKey d x).2.2.2.1 s K (staticCappedKey d x).2.2.1
    d (actualGraphRowParity k (staticCappedKey d x).2.2.1) (decodedRootRows x.1.1)).card:ℝ)

theorem staticObservationCertificate_moment {k : ℕ} (hk : k<2) (d s K : ℕ)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 1≤Fintype.card V) (key : StaticCappedKey V) (H : StaticObservationCertificate k d key) :
    (∑ x∈staticKeyFibre (k:=k) d key, staticObservedCoverScore k d s K x)≤
      observedForestMomentBound V s*((staticKeyFibre (k:=k) d key).card:ℝ) := by
  classical
  rcases key with ⟨b,m,uv,F,cap⟩
  have he : cap=true := H.cap
  subst cap
  let w (G : V⊕Bool→V⊕Bool→Bool) :=
    ((frozenMarkedCover F s K uv d (actualGraphRowParity k uv) (decodedRootRows G)).card:ℝ)
  have hr : (∑ x∈staticKeyFibre (k:=k) d (b,m,uv,F,true),staticObservedCoverScore k d s K x)=
      ∑ x∈staticKeyFibre (k:=k) d (b,m,uv,F,true),w x.1.1 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : staticCappedKey d x=(b,m,uv,F,true) := (Finset.mem_filter.mp hx).2
    unfold staticObservedCoverScore w
    rw [hx']
  rw [hr,staticCappedKey_fibre_sum hk d b m uv F H.bridgeFits w]
  have hc := staticCappedKey_fibre_sum hk d b m uv F H.bridgeFits (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  rw [hc]
  have h := physical_graph_observation_marked_budget H.A H.sym b H.Base (actualGraphOutsideParity V k)
    d (actualGraphRowParity k uv) H.r uv (Nat.mod_lt _ (by decide)) H.data H.parity hZ hdLo hdHi
    H.degree H.room H.roomLower s K hN H.budgetLower
  have hF : fullExposedEdges H.A H.sym b=F := H.exterior
  have hM : exactOutsideFullBudget H.A H.sym b H.Base=m.val-(if uv then 1 else 0) := H.budget
  dsimp only at h
  rw [hF,hM] at h
  exact h


/-- Actual fixed-edge-count, all-vertex-parity static comparison; a certificate is
required only at the observation key of each kept graph/mask, not all members of
that key. -/
theorem staticActualCommonCoverMoment {k : ℕ} (hk : k<2) (d s K : ℕ)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (q : ℝ) (hq : 0≤q) (hq' : q≤1)
    (kept : StaticParityGraphType V k × (Sym2 V→Bool)→Bool)
    (hReady : ∀ x,kept x=true → Nonempty (StaticObservationCertificate k d (staticCappedKey d x)))
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 1≤Fintype.card V) :
    (∑ G, min (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)) *
      (∑ b,maskWeight q b*(if kept (G,b) then staticObservedCoverScore k d s K (G,b) else 0)))≤
      observedForestMomentBound V s := by
  classical
  let vis (key : StaticCappedKey V) := decide (Nonempty (StaticObservationCertificate k d key))
  apply uniformMatchingSection_independent_mask staticGraphEdgeCount P
    (maskWeight q) hP hMass (maskWeight_nonneg q hq hq') (maskWeight_total q)
    (staticCappedKey d) (fun y=>y.2.1) Prod.fst (fun _ _=>rfl) (fun _ _=>rfl)
    kept vis (staticObservedCoverScore k d s K) (observedForestMomentBound V s)
    (fun _=>Nat.cast_nonneg _) (observedForestMomentBound_nonneg s)
  · intro key h
    have H : Nonempty (StaticObservationCertificate k d key) := of_decide_eq_true h
    exact staticObservationCertificate_moment hk d s K hZ hdLo hdHi hN key (Classical.choice H)
  · intro x hx
    exact decide_eq_true (hReady x hx)

end JSP960.BookPrivateCavity.SameM
