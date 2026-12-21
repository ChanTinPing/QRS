module

public import CriticalQueryTrueResidualSimplePathsNativeGeometry
public import TerminalDegreeNativeFinite
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference CriticalQuery.FixedSample
open TerminalInvariants RemovalProcess BookJointSurvival BookPrivateCavity BookPrivateCavity.SameM
open BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors OwnerLedger
open PreparedWitness PreparedCalibration PathLayout Replay OffPathEnvelope
open scoped Classical
noncomputable section
variable {g : Graph} {os : List Offer} {L N : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address (Fin 3) g os L) := Classical.decEq _

theorem p3_abort_cost_monotone {n ell J B H H' : ℕ} {m m' σ D : ℝ}
    (hH : H≤H') (hm : 0<m') (hm' : m'≤m) (hD : 0≤D) (hn : 0<(n:ℝ))
    (hp : 0<t4CutP n) :
    p3AbortCost n ell J B H m σ D ≤ p3AbortCost n ell J B H' m' σ D := by
  have hX : 0≤p3ExternalCost n ell σ D := by
    unfold p3ExternalCost scale
    positivity
  unfold p3AbortCost
  have h₁ : (2*(B:ℝ)*H)/m ≤ (2*(B:ℝ)*H')/m' :=
    (div_le_div_of_nonneg_right (by gcongr) (hm.trans_le hm').le).trans
      (div_le_div_of_nonneg_left (by positivity) hm hm')
  have h₂ : 3*(H:ℝ)*p3ExternalCost n ell σ D≤3*(H':ℝ)*p3ExternalCost n ell σ D := by gcongr
  linarith

set_option maxHeartbeats 1800000 in
theorem p3_native_finite_ratio
    (hw : ∀ a∈os.toFinset,Eligible g a) (hg : g.Nodup)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (x z : Fin N) (hxz : x≠z) (K ell J R M fuel B : ℕ) {σ D q δ err : ℝ}
    (hC : ¬t4RootedBoundedSizeBad K σ N g) (hN : 0<(N:ℝ)) (hp : 0<t4CutP N) (hp1 : t4CutP N≤1)
    (hD : D=(N:ℝ)*(t4CutP N)^2) (hD1 : 1≤D)
    (hSmall : D^ell*t4CutP N≤1) (hSmall' : D^ell≤(N:ℝ)*t4CutP N)
    (hK : 3*ell+2≤K) (hK' : 4+ell≤K) (hEll : 4≤ell)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hM' : (M:ℝ)≤2*D) (hF : fuel≤L+1) (hJ : 3*J+1≤L+1)
    (hRank : Fintype.card (OfferType os)≤fuel)
    (hV : ∀ e∈g.toFinset,e.1<N ∧ e.2<N) (hRange : ∀ T∈os,∀ x∈faceVerts T,x<N)
    (hB : ∀ u v : Fin N,u≠v →
      (hostHits (degreePhysicalGraph N g) u (neighbors (degreePhysicalGraph N g) v)).card≤B)
    (hDen : (N:ℝ)^2*(t4CutP N)^3/2≤((p3PhysicalSeedPool N g x z).card:ℝ))
    (hCal : ∀ a∈p3PhysicalSeedPool N g x z,∀ X : Layout (Fin 3) os L,
      (X.stem++X.left).length≤3*J+1 → (X.stem++X.right).length≤3*J+1 →
      ∀ get : Address (Fin 3) g os L→ℝ,
      pathConditions get fuel (rootCall X.r (p3PhysicalFocus g x z a X.r)) 1 (X.stem++X.left) →
      pathConditions get fuel (rootCall X.s (p3PhysicalFocus g x z a X.s)) 1 (X.stem++X.right) →
      SiteCalibrated X (p3PhysicalFocus g x z a) D fuel)
    (hMass : ∀ a∈p3PhysicalSeedPool N g x z, ∀ j : Fin 3,
      let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
      let pass := (μ (rootPass (rootCall j (p3PhysicalFocus g x z a j)) fuel (1:ℝ))).toReal
      (1-err)*q≤pass ∧ pass≤(1+err)*q)
    (hq : 0≤q) (hδ : 0≤δ) (hδ3 : δ≤1/3) (he0 : 0≤err) (he4 : err≤1/4)
    (hSlack : 4*err*q^3+p3AbortCost N ell J B (3*R*((3*J+3)*(2*M)))
      ((N:ℝ)^2*(t4CutP N)^3/2) σ D<δ*q^3) :
    let S := p3PhysicalSeedPool N g x z
    let hS : S.Nonempty := card_pos.mp (Nat.cast_pos.mp ((show 0<(N:ℝ)^2*(t4CutP N)^3/2 by positivity).trans_le hDen))
    let f := terminalSeedDegreeFraction (uniformRootLaw S hS) (p3RankTruth (g:=g) (os:=os) x z)
    probability (uniformFinite (GridRank (OfferType os)))
      (fun e=>f e≤(1-3*δ)*q^3 ∨ (1+3*δ)*q^3≤f e)≤
      4*Real.exp (-(R:ℝ)*q^3*δ^2/16) := by
  classical
  dsimp only
  let p := t4CutP N
  let den := (N:ℝ)^2*p^3/2
  have hd : 0<den := by dsimp only [den,p]; positivity
  let cap := (3*J+3)*(2*M)
  let Hmax := 3*R*cap
  let C := p3AbortCost N ell J B Hmax den σ D
  have hGap : 0<δ*q^3-(4*err*q^3+C) := sub_pos.mpr hSlack
  obtain ⟨m₀,hm₀⟩ := degree_mesh_fit ((Fintype.card (Address (Fin 3) g os L):ℝ)^2) _ hGap
  let A := p3PhysicalSeedPool N g x z
  have hA : A.Nonempty := card_pos.mp (by exact_mod_cast hd.trans_le hDen)
  have hAD (a : Fin N×Fin N) (ha : a∈A) : z≠a.1 ∧ a.1≠a.2 ∧ a.2≠x := by
    obtain ⟨_,_,h₃,h₁,_,h₂⟩ := residual_simple_seed_four_distinct _ x z hxz a (mem_filter.mp ha).1
    exact ⟨h₁,h₂,h₃.symm⟩
  apply p3_native_rank_probability (R:=R) (J:=3*J) (M:=M) (fuel:=fuel) (L:=L)
    (fun a ha=>hw a (List.mem_toFinset.mpr ha)) hg hRank x z A hA
    (p3PhysicalFocus g x z) hAD (fun a ha=>p3_physical_focus_eq x z a ha)
    (fun a ha=>p3_physical_plan_regular hCanon x z hxz a ha fuel hF) hM hq hδ hδ3 m₀
  intro m hm h
  let h' := p3DriverEffectiveHistory cap h
  let i := p3DriverIndex R h'.length
  let T := p3DriverHistoryKeys h'
  let H := p3DriverHistoryLabels h'
  have hh := p3_driver_effective_history_valid cap h
  have hHist : H.card≤Hmax := p3_driver_history_label_cap cap h' hh.1 hh.2
  have hb := p3_private_actual_abort_seed_mass hw K ell M fuel J B hC hN hp hp1 hD hD1 hSmall hSmall'
    hK hK' hEll hM hM' hF hJ hV hRange z x A hDen (p3PhysicalFocus g x z)
    (fun a ha=>p3_physical_seed_geometry hCanon x z hxz a ha) hCal i T H
    (p3_driver_fresh_checkpoints cap h' hh.1 hh.2) (p3_driver_seen_face h')
    (p3_driver_history_labels_bounded hRange h')
    (fun a ha hu hv=>p3_physical_focus_away x z a ha H hu hv) (p3_physical_seed_history x z B hB H)
  have hO : p3AbortCost N ell J B H.card A.card σ D≤C :=
    p3_abort_cost_monotone hHist hd hDen (by linarith) hN hp
  have hE : 4*err*q^3+C+(Fintype.card (Address (Fin 3) g os L):ℝ)^2/(m+1:ℝ)≤δ*q^3 := by
    linarith [hm₀ m hm]
  apply p3_driver_rates_from_averaged_abort (debt:=C) (err:=err) (fun y=>y∈A)
    (p3PhysicalFocus g x z) fuel (3*J) M h A hA (fun _=>id) hq he0 he4 hMass _ hE
  exact hb.trans hO

#print axioms p3_native_finite_ratio
end
end JSP960.TerminalDegreeAdaptive.ManySpines

