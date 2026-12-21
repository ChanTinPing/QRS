module

public import Response.ERLower.StarBayes
public import Response.ERLower.ReportTilt
@[expose] public section

/-! The finite star posterior of the output letter is exactly the R(P)
which enters the low- and high-information contractions. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k n : ℕ} {Y : Type} [Fintype Y]

theorem live_read_letter (a : Option (Fin k)) (s : State k) :
    live s * readLetter a s = readLetter a s := by
  cases a with
  | none =>
    by_cases h : 2≤s.card
    · have h' : s.card≠0 := by omega
      simp [readLetter,many,live,h,h']
    · simp [readLetter,many,h]
  | some a =>
    by_cases h : s={a}
    · rw [h]
      simp [readLetter,exactOne,live]
    · simp [readLetter,exactOne,h]

theorem product_report_avg (m : Fin n → Probe.Law (Option (Fin k)))
    (K : Fin n → Option (Fin k) → Probe.Law Y) (y : Fin n → Y)
    (hy : 0<(mixedLaw (tensor m) (independentReports K)).w y)
    (f : (Fin n → Option (Fin k)) → ℝ) :
    avg (bayesReport (tensor m) (independentReports K) y) f =
      avg (tensor (fun i => bayesReport (m i) (K i) (y i))) f := by
  unfold avg
  simp_rw [product_report_posterior m K y hy]
  rfl

theorem actual_output_letter (m : Fin n → Probe.Law (Option (Fin k))) (a : Option (Fin k)) :
    avg (tensor m) (fun x => readLetter a (physicalMissing x)) =
      rawLetter (List.ofFn (lawLetter ∘ m)) a := by
  unfold rawLetter
  rw [actual_word_eval]
  simp only [Function.comp_def,letterLaw_inverse]

theorem star_output_report (m : Fin n → Probe.Law (Option (Fin k)))
    (K : Fin n → Option (Fin k) → Probe.Law Y) (y : Fin n → Y)
    (hZ : 0<avg (tensor m) (fun x => live (physicalMissing x)))
    (hy : 0<(mixedLaw (tensor m) (independentReports K)).w y)
    (hZ' : 0<avg (bayesReport (tensor m) (independentReports K) y) (fun x => live (physicalMissing x)))
    (a : Option (Fin k)) :
    avg (bayesReport (reweight (tensor m) (fun x => live (physicalMissing x))
        (fun x => by unfold live; split <;> norm_num) hZ) (independentReports K) y)
        (fun x => readLetter a (physicalMissing x)) =
      normalizedLetter (List.ofFn (fun i => lawLetter (bayesReport (m i) (K i) (y i)))) a := by
  rw [tilted_report_read _ _ _ _ hZ y hy hZ']
  simp only [live_read_letter]
  rw [product_report_avg m K y hy (fun x => readLetter a (physicalMissing x)),
    product_report_avg m K y hy (fun x => live (physicalMissing x)),actual_output_letter,actual_word_valid]
  rfl

end Response.ERLower

#print axioms Response.ERLower.star_output_report
