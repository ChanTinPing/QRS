module

public import CriticalQueryTrueResidualSimplePathsNativeBracket
public import CriticalQueryTrueResidualSimplePathsNativeRates
public import TerminalDegreeAdaptiveCensoredJoint
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ} {A : Type*}
local instance : DecidableEq (Address (Fin 3) g os L) := Classical.decEq _
local instance (O : Type*) : DecidableEq (Event O) := Classical.decEq _
local instance (r m : ℕ) : DecidableEq (P3DriverRecord g os L r m) := Classical.decEq _

def p3GridTruth {m : ℕ} (live : A→Prop) [DecidablePred live]
    (c : A→List (Call (Fin 3) g os L)) (fuel : ℕ)
    (z : OfferType os→Fin (m+1)) (a : A) : Bool :=
  if live a then p3CanonicalTruth (c a) fuel (Fin.last (m+1))
    (fun o=>Fin.castSucc (z o.2)) else false

set_option maxHeartbeats 1000000 in
theorem p3_native_grid_probability {R m fuel J M : ℕ} {q δ : ℝ} [Fintype A] [DecidableEq A]
    (hw : ∀ a∈os.toFinset,Eligible g a) (live : A→Prop) [DecidablePred live]
    (c : A→List (Call (Fin 3) g os L)) (S : FiniteLaw A)
    (hc : ∀ a,live a→(∀ r∈c a,Regular (physicalCall r)) ∧
      (∀ r∈c a,fuel+r.history.back.length≤L+1) ∧ (c a).Pairwise (fun r s=>r.root≠s.root) ∧ (c a).length≤3)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hq : 0≤q) (hδ : 0≤δ) (hδ3 : δ≤1/3)
    (hRate : ∀ h : List (A×P3DriverRecord g os L R m),
      let k := join S (p3DriverPrivate live c fuel J M h)
      (1-δ)*q^3≤probability k (fun z=>degreeLowerCertificate z.2.2=true) ∧
      probability k (fun z=>degreeUpperCertificate z.2.2=true)≤(1+δ)*q^3) :
    let P := gridLaw (E:=OfferType os) m
    let f := terminalSeedDegreeFraction S (p3GridTruth live c fuel)
    probability P (fun z=> f z≤(1-3*δ)*q^3 ∨ (1+3*δ)*q^3≤f z)≤
      4*Real.exp (-(R:ℝ)*q^3*δ^2/16) := by
  classical
  dsimp only
  let P := gridLaw (E:=P3DriverKey g os L R) m
  let P₀ := gridLaw (E:=OfferType os) m
  let proj (x : P3DriverKey g os L R→Fin (m+1)) (t : OfferType os) := x (Sum.inl t)
  let T := p3GridTruth live c fuel (m:=m)
  let F := terminalSeedWitnessLaw P S R
  let k (h : List (A×P3DriverRecord g os L R m)) := join S (p3DriverPrivate live c fuel J M h)
  let aud (u : (P3DriverKey g os L R→Fin (m+1))×Path A R) :=
    degreePathAudit (p3DriverRun live c fuel J) u.1 R [] u.2
  let Lb (_ : List (A×P3DriverRecord g os L R m))
      (v : A×P3DriverRecord g os L R m) := degreeLowerCertificate v.2.2
  let Ub (_ : List (A×P3DriverRecord g os L R m))
      (v : A×P3DriverRecord g os L R m) := degreeUpperCertificate v.2.2
  have hI : mapLaw F id = F := by
    apply eqLaw_of_mass
    funext x
    rw [←reference_event_atom,reference_event_mapLaw]
    exact reference_event_atom F x
  have hB := terminal_degree_double_chernoff_from_censored_joint P S F k Lb Ub
    (fun z=>T (proj z)) R (q^3) δ (pow_nonneg hq _) hδ hδ3 id aud hI
    (p3_driver_native_path_law hw live c fuel J M hc hM S)
    (fun a=>(hRate a).1) (fun a=>(hRate a).2) (fun u _=>by
      obtain ⟨x,s⟩ := u
      have hs : ∀ a,live a→p3CanonicalTruth (c a) fuel (Fin.last (m+1))
          (fun o=>Fin.castSucc (x (Sum.inl o.2)))=T (proj x) a := by
        intro a ha
        simp [T,p3GridTruth,ha,proj]
      have hn : ∀ a,¬live a→T (proj x) a=false := by
        intro a ha
        simp [T,p3GridTruth,ha]
      have hh := p3_driver_path_bracket live c fuel J x (T (proj x)) hs hn R [] s
      have hb := degree_aligned_counts_bracket (T (proj x)) Lb Ub R [] [] s _ hh
      simpa only [aud,id,terminalTruthTrialCount] using hb)
  have hm : mapLaw P proj=P₀ :=
    degree_finite_iid_reindex Sum.inl Sum.inl_injective (fun _=>uniformFinite (Fin (m+1)))
  have hE := reference_event_mapLaw P proj
    (fun z=>terminalSeedDegreeFraction S T z≤(1-3*δ)*q^3 ∨
      (1+3*δ)*q^3≤terminalSeedDegreeFraction S T z)
  rw [hm] at hE
  change probability P₀ _=probability P _ at hE
  change probability P₀ _≤_
  rw [hE]
  exact hB

#print axioms p3_native_grid_probability
end
end JSP960.TerminalDegreeAdaptive.ManySpines

