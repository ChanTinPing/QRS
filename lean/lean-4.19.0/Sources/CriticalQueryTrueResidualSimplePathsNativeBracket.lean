module

public import CriticalQueryTrueResidualSimplePathsNativePathLaw
public import CriticalQueryTrueResidualSimplePathsRates
public import TerminalDegreeNativeBracket
@[expose] public section

/-! The logged numerical scout and the uncensored physical query use
the same real clocks, even off the no-ties event. The certificate
comparison therefore holds on every path. -/
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ} {A : Type*}
local instance : DecidableEq (Address (Fin 3) g os L) := Classical.decEq _
local instance (O : Type*) : DecidableEq (Event O) := Classical.decEq _
local instance (r m : ℕ) : DecidableEq (P3DriverRecord g os L r m) := Classical.decEq _

/-- The privately tagged checkpoint clocks vanish from the actual
completed answer; only the projection to physical offer clocks remains. -/
theorem p3_driver_completed_sound {R m : ℕ}
    (live : A→Prop) [DecidablePred live] (c : A→List (Call (Fin 3) g os L)) (fuel J : ℕ)
    (h : List (A×P3DriverRecord g os L R m)) (a : A) (ha : live a)
    (z : P3DriverKey g os L R→Fin (m+1)) (b : Bool)
    (hb : (p3DriverRun live c fuel J h a z).2=some b) :
    p3CanonicalTruth (c a) fuel (Fin.last (m+1))
      (fun o=>Fin.castSucc (z (Sum.inl o.2)))=b := by
  classical
  let i := p3DriverIndex R h.length
  let S := p3DriverHistoryKeys h
  let x (o : Event (Address (Fin 3) g os L)) := Fin.castSucc (z (p3DriverKey (i,o)))
  have he := degree_adapted_logged_record i Fin.castSucc p3DriverKey p3DriverKey z
    (degreeTaggedCap J) (degreePhysicalCapReject J) (degree_tagged_cap_natural J _ i) S []
    (p3PriorityPlan fuel (Fin.last (m+1)) (c a))
  have hA := congrArg Prod.snd he
  have hB := hA.trans ((degree_log_result_eq_censored _ _ _ _ _ _ []).trans
    (p3_private_plan_rank_congr i (c a) fuel J x
      (degreeFillEntryValue (Fin.last (m+1)) (fun o=>x (Event.read o)))
      (Fin.last (m+1)) (Fin.last (m+1)) (fun _ _=>Iff.rfl) (fun _=>Iff.rfl) S))
  have hC : p3PlanChecked i (c a) fuel J (Fin.last (m+1)) S (fun o=>x (Event.read o))=some b := by
    unfold p3PlanChecked
    rw [←hB]
    simpa only [p3DriverRun,degreePackedRecord,degreeStripTaggedRecord,p3DriverProgram,ite_eq_left ha,S,i] using! hb
  exact p3_plan_checked_sound i (c a) fuel J (Fin.last (m+1)) S _ b hC

theorem p3_driver_pointwise_certificates {R m : ℕ}
    (live : A→Prop) [DecidablePred live] (c : A→List (Call (Fin 3) g os L)) (fuel J : ℕ)
    (h : List (A×P3DriverRecord g os L R m)) (a : A)
    (z : P3DriverKey g os L R→Fin (m+1)) (truth : A→Bool)
    (hs : ∀ x,live x→p3CanonicalTruth (c x) fuel (Fin.last (m+1))
      (fun o=>Fin.castSucc (z (Sum.inl o.2)))=truth x)
    (hn : ∀ x,¬live x→truth x=false) :
    (degreeLowerCertificate (p3DriverRun live c fuel J h a z).2=true→truth a=true) ∧
    (truth a=true→degreeUpperCertificate (p3DriverRun live c fuel J h a z).2=true) := by
  apply degree_certificate_pointwise
  intro b hb
  by_cases hl : live a
  · exact (hs _ hl).symm.trans (p3_driver_completed_sound live c fuel J h a hl z b hb)
  · have he : false=b := by
      simpa [p3DriverRun,degreePackedRecord,p3DriverProgram,hl,degreeLogEval] using hb
    exact (hn _ hl).trans he

theorem p3_driver_path_bracket {R m : ℕ}
    (live : A→Prop) [DecidablePred live] (c : A→List (Call (Fin 3) g os L)) (fuel J : ℕ)
    (z : P3DriverKey g os L R→Fin (m+1)) (truth : A→Bool)
    (hs : ∀ x,live x→p3CanonicalTruth (c x) fuel (Fin.last (m+1))
      (fun o=>Fin.castSucc (z (Sum.inl o.2)))=truth x)
    (hn : ∀ x,¬live x→truth x=false)
    (n : ℕ) (h : List (A×P3DriverRecord g os L R m)) (s : Path A n) :
    degreeAlignedTrialBrackets truth
      (fun _ (v : A×P3DriverRecord g os L R m)=>degreeLowerCertificate v.2.2)
      (fun _ (v : A×P3DriverRecord g os L R m)=>degreeUpperCertificate v.2.2)
      n h s (degreePathAudit (p3DriverRun live c fuel J) z n h s) := by
  induction n generalizing h with
  | zero => trivial
  | succ n ih =>
    exact ⟨p3_driver_pointwise_certificates live c fuel J h s.1 z truth hs hn,ih _ s.2⟩

#print axioms p3_driver_completed_sound
#print axioms p3_driver_path_bracket
end
end JSP960.TerminalDegreeAdaptive.ManySpines

