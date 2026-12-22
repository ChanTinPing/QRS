module

public import TerminalDegreeNativeGridLaw
public import TerminalDegreePhysicalRows
@[expose] public section

/-! The same physical catalogue feeds both the exact finite path law
and the averaged private abort estimate. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors PrefixMixture
open PreparedWitness PreparedCalibration PathLayout Replay OffPathEnvelope
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L N : ℕ}
local instance : DecidableEq (Address Unit g os L) := Classical.decEq _
local instance (O : Type*) : DecidableEq (Event O) := Classical.decEq _
local instance (r m : ℕ) : DecidableEq (DegreeDriverRecord g os L r m) := Classical.decEq _

theorem degree_abort_inc_history {N ell J R S : ℕ} {σ D d : ℝ}
    (hd : 0≤d) (hD : 0≤D) (hR : R≤S) :
    degreeAbortCost N ell J R σ D d≤degreeAbortCost N ell J S σ D d := by
  have hcast : (R:ℝ)≤S := by exact_mod_cast hR
  have hpos : 0≤degreeSingleOldCost N ell σ D d := by
    unfold degreeSingleOldCost
    have hS : 0≤scale D := by unfold scale; positivity
    positivity
  unfold degreeAbortCost
  linarith [div_le_div_of_nonneg_right hcast hd,mul_le_mul_of_nonneg_right hcast hpos]

theorem degree_mesh_fit (A gap : ℝ) (hg : 0<gap) :
    ∃ m₀ : ℕ,∀ m≥m₀,A/(m+1:ℝ)≤gap := by
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (A/gap)
  refine ⟨m₀,fun m hm=> (div_le_iff₀ (by positivity : (0:ℝ)<(m:ℝ)+1)).mpr ?_⟩
  have hc : (m₀:ℝ)≤m := by exact_mod_cast hm
  have hh := (div_lt_iff₀ hg).mp hm₀
  nlinarith

set_option maxHeartbeats 2200000 in
/-- Complete finite quotient from the common host guard. No abstract
rates, extra probability law, or hypothetical tape is assumed. -/
theorem degree_native_finite_ratio
    (hw : ∀ a∈os.toFinset,Eligible g a) (hg : g.Nodup)
    (K ell J R M fuel : ℕ) {σ D q δ err : ℝ}
    (hC : ¬t4RootedBoundedSizeBad K σ N g) (hN : 0<(N:ℝ)) (hp : 0<t4CutP N) (hp1 : t4CutP N≤1)
    (hD : D=(N:ℝ)*(t4CutP N)^2) (hD1 : 1≤D)
    (hSmall : D^ell*t4CutP N≤1) (hSmall' : D^ell≤(N:ℝ)*t4CutP N) (hK : 10+ell≤K) (hEll : 1<ell)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hM' : (M:ℝ)≤2*D) (hF : fuel≤L+1) (hJ : J+1≤L+1)
    (hRank : Fintype.card (OfferType os)≤fuel)
    (hV : ∀ e∈g.toFinset,e.1<N ∧ e.2<N) (hRange : ∀ T∈os,∀ x∈faceVerts T,x<N)
    (hDen : ∀ u : Fin N, (N:ℝ)*t4CutP N/2≤((degreeSite (degreePhysicalGraph N g) u).card:ℝ))
    (hCal : ∀ e : HostEdge g,
      (∀ X : Layout Unit os L,
        (X.stem++X.left).length≤J+1 → (X.stem++X.right).length≤J+1 →
        ∀ get : Address Unit g os L→ℝ,
        pathConditions get fuel (rootCall X.r ({e}:Finset (HostEdge g))) 1 (X.stem++X.left) →
        pathConditions get fuel (rootCall X.s ({e}:Finset (HostEdge g))) 1 (X.stem++X.right) →
        SiteCalibrated X (fun _=>{e}) D fuel) ∧
      (1-err)*q≤(callMass (rootCall (L:=L) (os:=os) () ({e}:Finset (HostEdge g))) fuel 1).toReal ∧
      (callMass (rootCall (L:=L) (os:=os) () ({e}:Finset (HostEdge g))) fuel 1).toReal≤(1+err)*q)
    (hq : 0≤q) (hδ : 0≤δ) (hδ3 : δ≤1/3)
    (hSlack : err*q+degreeAbortCost N ell J (3*R*((J+1)*(2*M))) σ D ((N:ℝ)*t4CutP N/2)<δ*q) :
    probability (uniformFinite (GridRank (OfferType os)))
      (fun e=>degreeRatioBad (degreePhysicalGraph N g)
        (degreePhysicalGraph N (scan g (List.ofFn (fun i=>(e i).1))).1) q δ)≤
      (N:ℝ)*4*Real.exp (-(R:ℝ)*q*δ^2/16) := by
  classical
  let p := t4CutP N
  let d := (N:ℝ)*p/2
  let cap := (J+1)*(2*M)
  let Hmax := 3*R*cap
  have hd : 0≤d := by dsimp only [d,p]; positivity
  have hHd : ∀ a, d≤a → degreeAbortCost N ell J Hmax σ D a≤degreeAbortCost N ell J Hmax σ D d := by
    intro a ha
    have hd' : 0<d := by dsimp only [d,p]; positivity
    have hA : 0<a := hd'.trans_le ha
    have hi : a⁻¹≤d⁻¹ := inv_anti₀ hd' ha
    have hS : 0≤scale D := by unfold scale; positivity
    have hO : degreeSingleOldCost N ell σ D a≤degreeSingleOldCost N ell σ D d := by
      unfold degreeSingleOldCost
      gcongr
    unfold degreeAbortCost
    exact add_le_add (add_le_add (add_le_add (div_le_div_of_nonneg_left (by positivity) hd' ha) le_rfl) le_rfl)
      (mul_le_mul_of_nonneg_left hO (by positivity))
  let B := degreeAbortCost N ell J Hmax σ D d
  have hGap : 0<δ*q-(err*q+B) := sub_pos.mpr hSlack
  obtain ⟨m₀,hm₀⟩ := degree_mesh_fit ((Fintype.card (Address Unit g os L):ℝ)^2) _ hGap
  apply degree_native_rank_probability (L:=L) (fun a ha=>hw a (List.mem_toFinset.mpr ha)) hg hRank m₀
  intro m hm
  let G := degreePhysicalGraph N g
  have hU (u : Fin N) : (degreeSite G u).Nonempty :=
    degree_grid_site_nonempty g u p hN hp (hDen u)
  apply degree_native_grid_probability (R:=R) (m:=m) (fuel:=fuel) (J:=J) hw hq hδ hδ3 hU
    (fun _ _ hv=>degree_grid_call_regular hv fuel hF) hM
  intro u h
  let S := degreeSite G u
  let c := degreeGridCall g os L u
  let h' := degreeDriverEffectiveHistory cap h
  let i := degreeDriverIndex R h'.length
  let T := degreeDriverHistoryKeys h'
  let H := degreeDriverHistoryLabels h'
  let focus (v : Fin N) (_ : Unit) := degreeGridFocus g (edge u.val v.val)
  have hSeed (v : Fin N) (hv : v∈S) : u≠v ∧ edge u.val v.val∈g.toFinset ∧
      (physicalCall (c v)).focus={edge u.val v.val} := by
    obtain ⟨huv,he⟩ := (degree_physical_site_iff g u v).mp hv
    exact ⟨huv,he,degree_grid_focus_physical he⟩
  have hfoc (v : Fin N) (hv : v∈S) : degreeGridFocus g (edge u.val v.val)={⟨edge u.val v.val,(hSeed v hv).2.1⟩} := by
    simp [degreeGridFocus,(hSeed v hv).2.1]
  have hh := degree_driver_effective_history_valid cap h
  have hHist : H.card≤Hmax := degree_driver_history_label_cap cap h' hh.1 hh.2
  have hMass (v : Fin N) (hv : v∈S) :
      (1-err)*q≤(callMass (c v) fuel 1).toReal ∧ (callMass (c v) fuel 1).toReal≤(1+err)*q := by
    unfold c degreeGridCall
    rw [hfoc v hv]
    exact (hCal _).2
  have HCal (v : Fin N) (hv : v∈S) :
      ∀ X : Layout Unit os L,
        (X.stem++X.left).length≤J+1 → (X.stem++X.right).length≤J+1 →
        ∀ get : Address Unit g os L→ℝ,
        pathConditions get fuel (rootCall X.r (focus v X.r)) 1 (X.stem++X.left) →
        pathConditions get fuel (rootCall X.s (focus v X.s)) 1 (X.stem++X.right) →
        SiteCalibrated X (focus v) D fuel := by
    have hff : focus v=(fun _=>{⟨edge u.val v.val,(hSeed v hv).2.1⟩}) := by funext r; exact hfoc v hv
    rw [hff]
    exact (hCal _).1
  have hA := degree_private_abort_seed_mass hw N K ell M fuel J hC hN hp hp1 hD hD1 hSmall hSmall'
    hK hEll hM hM' hF hJ hV hRange u S (hDen u) focus hSeed HCal i T H
    (degree_driver_fresh_checkpoints cap h' hh.1 hh.2)
    (degree_driver_seen_face h') (degree_driver_history_labels_bounded hRange h')
  have hO : degreeAbortCost N ell J H.card σ D S.card≤B := by
    exact (degree_abort_inc_history (le_trans hd (hDen u)) (by linarith) hHist).trans
      (hHd _ (hDen u))
  apply degree_driver_rates_from_averaged_abort ((degreePhysicalGraph N g).Adj u) c fuel J M h S
    (hU u) (fun v hv=>⟨(hSeed v hv).1,(hSeed v hv).2.1⟩) hMass (hA.trans hO)
  exact (add_le_add_right (hm₀ m hm) (err*q+B)).trans_eq (by ring)

#print axioms degree_native_finite_ratio
end
end JSP960.TerminalDegreeAdaptive
