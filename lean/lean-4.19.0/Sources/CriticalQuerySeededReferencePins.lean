module

public import CriticalQuerySeededReferencePath
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem seeded_reference_tape_ignores_seed_bits (R : Finset V) (roots : List V)
    (gate : RefFIFOState V→Prop) (i : ℕ) (x y : Finset V→Bool)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (hxy : ∀ e,e∉Z→x e=y e) :
    seededReferenceTape R roots gate i x=seededReferenceTape R roots gate i y := by
  apply (seededReferenceTape_fiber R roots gate i x y).mpr
  let A := seededReferenceFIFO R
  let s := seededReferenceStart roots
  let n := seededReferenceTime R roots gate x i
  apply (A.trace_fiber_iff y x n s).mpr
  intro e b h
  have hn : e∉Z := fun he=>reference_birth_never_reads_found R [] (R.card+1) n y s e b (hZ e he) h
  exact (hxy e hn).trans ((A.trace_fiber_iff y y n s).mp rfl e b h)

theorem seeded_reference_report_ignores_seed_bits (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (gate : RefFIFOState V→Prop)
    (W k n : ℕ) (x y : Finset V→Bool)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (hxy : ∀ e,e∉Z→x e=y e) :
    referenceGraphReportPath (seededReferenceCountStep R roots gate W) n k x=
      referenceGraphReportPath (seededReferenceCountStep R roots gate W) n k y := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    let O := seededReferenceCountStep R roots gate W
    change (O k x,referenceGraphReportPath O n (k+1) x)=
      (O k y,referenceGraphReportPath O n (k+1) y)
    exact Prod.ext (seeded_reference_output_observable R roots hRoots hND gate W k x y
      (seeded_reference_tape_ignores_seed_bits R roots gate (k+1) x y Z hZ hxy)) (ih (k+1))


variable [Fintype V]

theorem seeded_reference_graph_tape_independent_of_pins
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (gate : RefFIFOState V→Prop) (W H : ℕ)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) (A : (↥Z→Bool)→Prop)
    (B : Path (IntegerAction W) H→Prop) :
    let P := bitField (E:=Finset V) q hq hq1
    let out := referenceGraphReportPath (seededReferenceCountStep R roots gate W) H 0
    eventProb P (fun x=>A (fun e : ↥Z=>x e.val) ∧ B (out x))=
      eventProb (bitField (E:=↥Z) q hq hq1) A * eventProb P (fun x=>B (out x)) := by
  dsimp only
  let P := bitField (E:=Finset V) q hq hq1
  let out := referenceGraphReportPath (seededReferenceCountStep R roots gate W) H 0
  let ext (z : {e // e∉Z}→Bool) (e : Finset V) : Bool := if he : e∉Z then z ⟨e,he⟩ else false
  let C (z : {e // e∉Z}→Bool) := B (out (ext z))
  have hObs (x : Finset V→Bool) : B (out x)=C (fun e=>x e.val) := by
    unfold C
    refine congrArg B (seeded_reference_report_ignores_seed_bits R roots hRoots hND gate W 0 H _ _ Z hZ ?_)
    intro e he
    simp only [ext,dite_eq_left he]
  have h1 := eventProb_bit_split Z q hq hq1 A C
  have h2 := eventProb_bit_split Z q hq hq1 (fun _=>True) C
  dsimp only at h1 h2
  change eventProb P (fun x=>A (fun e : ↥Z=>x e.val) ∧ C (fun e=>x e.val))=_ at h1
  change eventProb P (fun x=>True ∧ C (fun e=>x e.val))=_ at h2
  simp only [true_and,eventProb_true,one_mul,←hObs] at h2
  rw [←h2] at h1
  simpa only [←hObs] using h1

#print axioms seeded_reference_graph_tape_independent_of_pins
end
end JSP960.CriticalQuery.FixedSample
