module

public import ERReportOrbitStock
public import Response.ERLower.SingleStage
@[expose] public section
/-! When the source guard depends only on the true reversal census, the
original conditional stage can forget the full ordered request list,
even jointly with its realized word and entire visible matching. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S]
  {m h H : ℕ} {rev : A → A}

def requestCensus (rev : A → A) (a : Fin m → A) : Counts (RequestOrbit rev) :=
  vector (List.ofFn (orbitOf rev ∘ a))

abbrev RealizedCensus (rev : A → A) (m : ℕ) :=
  Set.range (fun a : Fin m → A => requestCensus rev a)

instance census_fintype : Fintype (RealizedCensus rev m) := Fintype.ofFinite _

def toCensus (a : Fin m → A) : RealizedCensus rev m :=
  ⟨requestCensus rev a,⟨a,rfl⟩⟩

def censusRep (c : RealizedCensus rev m) : Fin m → A := c.property.choose

omit [Fintype A] in
theorem rep_census (c : RealizedCensus rev m) : requestCensus rev (censusRep c) = c.val :=
  c.property.choose_spec

def prefixCensus (x : Z × (Fin m → A)) : Z × RealizedCensus rev m := (x.1,toCensus x.2)

variable (B : SingleStage rev Z Y S m h H)

def orbitGuard (x : Z × RealizedCensus rev m) : Prop := B.event (x.1,censusRep x.2)

theorem eventCensus
    (factored : ∀ (z : Z) (a b : Fin m → A), requestCensus rev a = requestCensus rev b →
      (B.event (z,a) ↔ B.event (z,b))) (x : Z × (Fin m → A)) :
    B.event x ↔ orbitGuard B (prefixCensus x) :=
  factored x.1 x.2 (censusRep (toCensus x.2)) (rep_census (toCensus x.2)).symm

def censusPrefixLaw : Probe.Law (Z × RealizedCensus rev m) :=
  push (prefixLaw B.q B.requests m) prefixCensus

theorem census_positive
    (factored : ∀ (z : Z) (a b : Fin m → A), requestCensus rev a = requestCensus rev b →
      (B.event (z,a) ↔ B.event (z,b))) :
    bad (censusPrefixLaw B) (orbitGuard B) < 1 := by
  unfold censusPrefixLaw
  rw [bad_image]
  convert B.positive using 2
  funext x
  exact propext (eventCensus B factored x).symm

abbrev SelectedCensus := {x // orbitGuard B x}

abbrev censusInjection (x : SelectedCensus B) :=
  B.Injection ⟨(x.val.1,censusRep x.val.2),x.property⟩

instance census_inhabited (x : SelectedCensus B) : Nonempty (censusInjection B x) :=
  B.matched_prefix ⟨(x.val.1,censusRep x.val.2),x.property⟩

def toSelected (factored : ∀ (z : Z) (a b : Fin m → A), requestCensus rev a = requestCensus rev b →
      (B.event (z,a) ↔ B.event (z,b))) (x : B.Prefix) : SelectedCensus B :=
  ⟨prefixCensus x.val,(eventCensus B factored x.val).mp x.property⟩

theorem census_select_avg
    (factored : ∀ (z : Z) (a b : Fin m → A), requestCensus rev a = requestCensus rev b →
      (B.event (z,a) ↔ B.event (z,b))) (F : SelectedCensus B → ℝ) :
    avg (select _ _ B.positive) (fun x => F (toSelected B factored x)) =
      avg (select _ _ (census_positive B factored)) F := by
  let f (x : Z × RealizedCensus rev m) : ℝ :=
    if hx : orbitGuard B x then F ⟨x,hx⟩ else 0
  have e1 : ∀ x : B.Prefix, F (toSelected B factored x) = f (prefixCensus x.val) :=
    fun x => by
      have hx : orbitGuard B (prefixCensus x.val) := (toSelected B factored x).property
      unfold f toSelected
      rw [dite_eq_left hx]
  have e2 : ∀ x : SelectedCensus B, F x = f x.val :=
    fun x => by unfold f; rw [dite_eq_left x.property]
  have h₁ := congrArg (avg (select _ _ B.positive)) (funext e1)
  have h₂ := congrArg (avg (select _ _ (census_positive B factored))) (funext e2)
  rw [h₁,h₂]
  rw [avg_select B.positive (fun x => f (prefixCensus x)),avg_select (census_positive B factored) f]
  let q := prefixLaw B.q B.requests m
  have he (x : Z × (Fin m → A)) :
      (keep B.event).bit x = (keep (orbitGuard B)).bit (prefixCensus x) := by
    have hP := propext (eventCensus B factored x)
    simp only [keep,hP]
  have ee : prob q (keep B.event) = prob (censusPrefixLaw B) (keep (orbitGuard B)) := by
    unfold prob censusPrefixLaw
    rw [avg_push]
    exact congrArg (avg q) (funext he)
  have hp : 0 < prob q (keep B.event) := by
    have h := B.positive
    change 1 - prob q (keep B.event) < 1 at h
    linarith
  apply mul_left_cancel₀ hp.ne'
  conv_rhs => lhs; rw [ee]
  rw [bayes,bayes]
  unfold censusPrefixLaw
  rw [avg_push]
  exact congrArg (avg q) (funext fun x => by rw [he])

theorem original_expect_only_census
    (factored : ∀ (z : Z) (a b : Fin m → A), requestCensus rev a = requestCensus rev b →
      (B.event (z,a) ↔ B.event (z,b))) (F : (z : Z) → Pairing rev (B.words z) → ℝ) :
    avg B.original (fun x => F (B.raw x) (B.state x)) =
      avg (select _ _ (census_positive B factored)) (fun x =>
        avg (Probe.uniform (censusInjection B x)) (fun d => F x.val.1 (sewBlank B.hr d))) := by
  change avg B.original (fun x => F x.1.val.1 (sewBlank B.hr x.2)) = _
  rw [SingleStage.original,avg_stacked,← census_select_avg B factored]
  apply congrArg (avg (select _ _ B.positive))
  funext x
  let s := toSelected B factored x
  let a := B.canonicalPrefix x
  let b : censusInjection B s := Classical.choice inferInstance
  have e : requestCensus rev x.val.2 = requestCensus rev (censusRep s.val.2) := by
    rw [rep_census]
    rfl
  exact actual_orbit_graph_kernel rev B.hr a b e (F x.val.1)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.original_expect_only_census
