module

public import TerminalDegreeActualInternalRoster
public import TerminalDegreeAllForkMass
@[expose] public section

/-! Terminal-degree first-extra debt at a genuine single-edge scout.
Positivity of the initial neighbor and its numeric population are
the only seed data charged in the short chart bound. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival
open Catalog Visits PriorCompetition RareCover PathLayout LayoutDegrees SeedAndAncestors
open PreparedWitness PreparedCalibration LongBin WitnessMass OffPathEnvelope
open CanonicalDefect Chronological SeedOrigin ActualSpines VisitUnique
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ}

def degreeActualInternalBad
    (hi : ∀ T∈os,Eligible g T) (c : Call Unit g os L) (fuel J : ℕ) (u x : ℕ) :
    Set (Address Unit g os L→ℝ) :=
  {get | (∀ o,get o∈Icc (0:ℝ) 1) ∧
    (DegreeTrace c fuel 1 get).countP degreeEntryBit≤J ∧
    ∃ (pre : List (Event (Op Unit g os L))) (q : Op Unit g os L) (post : List (Event (Op Unit g os L))),
      DegreeTrace c fuel 1 get=pre.map CanonicalDefect.erase++Event.enter q.1::post.map CanonicalDefect.erase ∧
      ∃ G : ExtraAt (spec hi (·=c)) pre.reverse q,Origin {edge u x} {u,x} G.before.state}

set_option maxHeartbeats 1100000 in
theorem degree_actual_internal_bad_budget
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (N K ell M fuel J : ℕ) {σ D : ℝ}
    (hC : ¬t4RootedBoundedSizeBad K σ N g) (hN : 0<(N:ℝ)) (hp : 0<t4CutP N)
    (hp1 : t4CutP N≤1) (hD : D=(N:ℝ)*(t4CutP N)^2) (hD1 : 1≤D)
    (hSmall : D^ell*t4CutP N≤1) (hK : 10+ell≤K)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hM' : (M:ℝ)≤2*D) (hF : fuel≤L+1)
    (hg : ∀ e∈g.toFinset,e.1<N ∧ e.2<N)
    (u : Fin N) (S : Finset (Fin N)) (hDen : (N:ℝ)*t4CutP N/2≤(S.card:ℝ))
    (focus : Fin N→Unit→Finset (HostEdge g))
    (hSeed : ∀ x∈S,u≠x ∧ edge u.val x.val∈g.toFinset ∧
      (physicalCall (rootCall (os:=os) (L:=L) () (focus x ()))).focus={edge u.val x.val})
    (hCal : ∀ x∈S, ∀ X : Layout Unit os L,
      (X.stem++X.left).length≤J → (X.stem++X.right).length≤J →
      ∀ get : Address Unit g os L→ℝ,
      pathConditions get fuel (rootCall X.r (focus x X.r)) 1 (X.stem++X.left) →
      pathConditions get fuel (rootCall X.s (focus x X.s)) 1 (X.stem++X.right) →
      SiteCalibrated X (focus x) D fuel) :
    let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
    (∑ x∈S,(μ (degreeActualInternalBad (fun T h=>hw T (List.mem_toFinset.mpr h))
      (rootCall () (focus x ())) fuel J u.val x.val)).toReal)/(S.card:ℝ) ≤
      (10+ell:ℝ)^(3*ell+2)*(N:ℝ)^σ*(2*t4CutP N+(D^ell)⁻¹)*(scale D)^15 := by
  classical
  let hi := fun T h=>hw T (List.mem_toFinset.mpr h)
  let cr (x : Fin N) := rootCall (os:=os) (L:=L) () (focus x ())
  let W (x : Fin N) a b c := degreeInternalForkRoster (os:=os) (L:=L) N ell J fuel u x () (focus x ()) a b c
  let E (x : Fin N) := degreeActualInternalBad hi (cr x) fuel J u.val x.val
  have hReg (x) (hx : x∈S) : Regular (physicalCall (cr x)) :=
    Or.inl ⟨rfl,by simp [cr,(hSeed x hx).2.2]⟩
  let info (x : Fin N) (a b c : ℕ) (p : DegreeForkWords os) (h : p∈W x a b c) :=
    (degree_internal_fork_roster_spec N ell J fuel u x () (focus x ()) a b c p).mp h
  have hLen (x : Fin N) (a b c : ℕ) (p : DegreeForkWords os) (h : p∈W x a b c) :
      p.1.length=a ∧ p.2.1.length=b ∧ p.2.2.length=c :=
    ⟨route_length _ _ _ (info x a b c p h).1.1,route_length _ _ _ (info x a b c p h).1.2.1,
      route_length _ _ _ (info x a b c p h).1.2.2⟩
  have hLegal (x : Fin N) (a b c : ℕ) (p : DegreeForkWords os) (h : p∈W x a b c) :
      DegreeLegalFork (cr x) p := (info x a b c p h).2.2.2.2.1
  refine degree_first_extra_seed_average hw N K ell M fuel J hC hN hp hp1 hD hD1 hSmall hK hM hM' hF hg
    u S hDen focus hReg W (fun x _ a b c p h=>hLen x a b c p h)
    (fun x _ a b c p h=>hLegal x a b c p h) ?cal ?positive ?short ?long E ?cover
  case cal =>
    intro x hx a b c p hp'
    let X := degreeForkLayout () (focus x ()) p (hLegal x a b c p hp')
    have hI := (info x a b c p hp').2
    have hLe : (X.stem++X.left).length≤J := by simpa [X,degreeForkLayout,hLen x a b c p hp'] using hI.2.1
    have hRi : (X.stem++X.right).length≤J := by simpa [X,degreeForkLayout,hLen x a b c p hp'] using hI.2.2.1
    obtain ⟨get,hL,hR⟩:=hI.2.2.2.2.1
    exact hCal x hx X hLe hRi get hL hR
  case positive =>
    intro x _ a b c p hp'
    exact (info x a b c p hp').2.1
  case short =>
    intro x _ a b c hb p hp'
    exact (info x a b c p hp').2.2.2.2.2.2.1 hb
  case long =>
    intro x _ a b c hc p hp'
    exact (info x a b c p hp').2.2.2.2.2.2.2 hc
  case cover =>
    intro x hx z hZ
    obtain ⟨hu,hJ,pre,q,post,hSplit,G,hO⟩:=hZ
    have hNodup : (DegreeTrace (cr x) fuel 1 z).Nodup :=
      canonicalVisits_nodup (cr x) fuel 1 z (by
        change fuel ≤ L + 1
        exact hF)
    exact ⟨hu,degree_internal_fork_actual_cover hi () (focus x ()) fuel J hF z pre post q hSplit hNodup hJ G
      N ell u x (hSeed x hx).1 (hSeed x hx).2.1 hO (hSeed x hx).2.2 hg⟩

#print axioms degree_actual_internal_bad_budget
end
end JSP960.TerminalDegreeAdaptive
