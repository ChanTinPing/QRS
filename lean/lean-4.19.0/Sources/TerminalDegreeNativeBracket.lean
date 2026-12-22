module

public import TerminalDegreeNativeRates
public import TerminalDegreePointwiseBookBracket
@[expose] public section

/-! The logged numerical scout and the uncensored physical query use
the same real clocks, even off the no-ties event. The certificate
comparison therefore holds on every path. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ} {A : Type*}
local instance : DecidableEq (Address Unit g os L) := Classical.decEq _
local instance (O : Type*) : DecidableEq (Event O) := Classical.decEq _
local instance (r m : ℕ) : DecidableEq (DegreeDriverRecord g os L r m) := Classical.decEq _

/-- The privately tagged checkpoint clocks vanish from the actual
completed answer; only the projection to physical offer clocks remains. -/
theorem degree_driver_completed_sound {R m : ℕ}
    (live : A→Prop) [DecidablePred live] (c : A→Call Unit g os L) (fuel J : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m)) (a : A) (ha : live a)
    (z : DegreeDriverKey g os L R→Fin (m+1)) (b : Bool)
    (hb : (degreeDriverRun live c fuel J h a z).2=some b) :
    (canonicalVisits (c a) fuel (Fin.last (m+1))
      (fun o=>Fin.castSucc (z (Sum.inl o.2)))).2=b := by
  classical
  let i := degreeDriverIndex R h.length
  let S := degreeDriverHistoryKeys h
  let x (o : Event (Address Unit g os L)) := Fin.castSucc (z (degreeDriverKey (i,o)))
  have he := degree_adapted_logged_record i Fin.castSucc degreeDriverKey degreeDriverKey z
    (degreeTaggedCap J) (degreePhysicalCapReject J) (degree_tagged_cap_natural J _ i) S []
    (degreePriorityScout (c a) fuel (Fin.last (m+1)))
  have hA := congrArg Prod.snd he
  have hB := hA.trans ((degree_log_result_eq_censored _ _ _ _ _ _ []).trans
    (degree_scout_checked_values_only_reads i (c a) fuel J (Fin.last (m+1)) S x))
  have hC : degreeScoutChecked i (c a) fuel J (Fin.last (m+1)) S (fun o=>x (Event.read o))=some b := by
    rw [←hB]
    simpa only [degreeDriverRun, degreePackedRecord, degreeDriverProgram, degreeStripTaggedRecord,
      ite_eq_left ha, S, i] using hb
  exact degree_scout_checked_sound i (c a) fuel J (Fin.last (m+1)) S _ b hC

theorem degree_driver_pointwise_certificates {R m : ℕ}
    (live : A→Prop) [DecidablePred live] (c : A→Call Unit g os L) (fuel J : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m)) (a : A)
    (z : DegreeDriverKey g os L R→Fin (m+1)) (truth : A→Bool)
    (hs : ∀ x,live x→(canonicalVisits (c x) fuel (Fin.last (m+1))
      (fun o=>Fin.castSucc (z (Sum.inl o.2)))).2=truth x)
    (hn : ∀ x,¬live x→truth x=false) :
    (degreeLowerCertificate (degreeDriverRun live c fuel J h a z).2=true→truth a=true) ∧
    (truth a=true→degreeUpperCertificate (degreeDriverRun live c fuel J h a z).2=true) := by
  apply degree_certificate_pointwise
  intro b hb
  by_cases hl : live a
  · exact (hs _ hl).symm.trans (degree_driver_completed_sound live c fuel J h a hl z b hb)
  · have he : false=b := by
      simpa [degreeDriverRun,degreePackedRecord,degreeDriverProgram,hl,degreeLogEval] using hb
    exact (hn _ hl).trans he

theorem degree_driver_path_bracket {R m : ℕ}
    (live : A→Prop) [DecidablePred live] (c : A→Call Unit g os L) (fuel J : ℕ)
    (z : DegreeDriverKey g os L R→Fin (m+1)) (truth : A→Bool)
    (hs : ∀ x,live x→(canonicalVisits (c x) fuel (Fin.last (m+1))
      (fun o=>Fin.castSucc (z (Sum.inl o.2)))).2=truth x)
    (hn : ∀ x,¬live x→truth x=false)
    (n : ℕ) (h : List (A×DegreeDriverRecord g os L R m)) (s : Path A n) :
    degreeAlignedTrialBrackets truth
      (fun _ (v : A×DegreeDriverRecord g os L R m)=>degreeLowerCertificate v.2.2)
      (fun _ (v : A×DegreeDriverRecord g os L R m)=>degreeUpperCertificate v.2.2)
      n h s (degreePathAudit (degreeDriverRun live c fuel J) z n h s) := by
  induction n generalizing h with
  | zero => trivial
  | succ n ih =>
    exact ⟨degree_driver_pointwise_certificates live c fuel J h s.1 z truth hs hn,ih _ s.2⟩

#print axioms degree_driver_completed_sound
#print axioms degree_driver_path_bracket
end
end JSP960.TerminalDegreeAdaptive
