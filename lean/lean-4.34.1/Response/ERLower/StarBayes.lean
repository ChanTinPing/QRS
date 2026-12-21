module

public import Response.ERLower.ProductBayes
public import Response.ERLower.Calibration
@[expose] public section

/-! The actual validity event for a finite star is exactly the missing-set
readout. Its posterior law is not an abstract letter table. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k n : ℕ}

def letterLaw (p : Letter k) : Probe.Law (Option (Fin k)) where
  w
    | none => wildProb p
    | some a => p.p a
  nonneg
    | none => sub_nonneg.mpr p.sub
    | some a => p.nn a
  total := by rw [Fintype.sum_option]; unfold wildProb; ring

def lawLetter (m : Probe.Law (Option (Fin k))) : Letter k where
  p a := m.w (some a)
  nn a := m.nonneg _
  sub := by
    have H := m.total
    rw [Fintype.sum_option] at H
    linarith only [H,m.nonneg none]

theorem letterLaw_inverse (m : Probe.Law (Option (Fin k))) :
    letterLaw (lawLetter m)=m := by
  have h (a : Option (Fin k)) : (letterLaw (lawLetter m)).w a=m.w a := by
    cases a with
    | none =>
      have H := m.total
      rw [Fintype.sum_option] at H
      change 1-(∑ a,m.w (some a))=m.w none
      linarith only [H]
    | some a => rfl
  generalize hN : letterLaw (lawLetter m) = new at h ⊢
  cases m with
  | mk w hn ht =>
    cases new with
    | mk v hn' ht' =>
      have e : v=w := funext h
      cases e
      rfl

def eraseNamed (a : Option (Fin k)) (s : State k) : State k :=
  match a with
  | none => s
  | some b => s.erase b

def physicalMissing (x : Fin n → Option (Fin k)) : State k :=
  (List.ofFn x).foldr eraseNamed univ

theorem physicalMissing_cons (a : Option (Fin k)) (x : Fin n → Option (Fin k)) :
    physicalMissing (@Fin.cons n (fun _ => Option (Fin k)) a x) = eraseNamed a (physicalMissing x) := by
  unfold physicalMissing
  rw [List.ofFn_succ]
  simp

theorem step_as_letter_law (p : Letter k) (f : State k → ℝ) (s : State k) :
    Channel.step p f s = avg (letterLaw p) (fun a => f (eraseNamed a s)) := by
  unfold avg
  rw [Fintype.sum_option]
  rfl

theorem actual_word_eval (p : Fin n → Letter k) (f : State k → ℝ) :
    E (List.ofFn p) f =
      avg (tensor (fun i => letterLaw (p i))) (fun x => f (physicalMissing x)) := by
  induction n generalizing f with
  | zero => simp [E,physicalMissing]
  | succ n ih =>
    rw [List.ofFn_succ,E,tensor_cons]
    simp only [physicalMissing_cons]
    rw [Probe.swap]
    simp_rw [← step_as_letter_law]
    exact ih _ _

theorem actual_word_valid (m : Fin n → Probe.Law (Option (Fin k))) :
    avg (tensor m) (fun x => live (physicalMissing x)) = Channel.Z (List.ofFn (lawLetter ∘ m)) := by
  unfold Channel.Z
  rw [actual_word_eval]
  simp only [Function.comp_def,letterLaw_inverse]

theorem star_valid_report (m : Fin n → Probe.Law (Option (Fin k))) {Y : Type} [Fintype Y]
    (K : Fin n → Option (Fin k) → Probe.Law Y) (y : Fin n → Y)
    (hZ : 0<avg (tensor m) (fun x => live (physicalMissing x)))
    (hy : 0<(mixedLaw (tensor m) (independentReports K)).w y) :
    (mixedLaw (reweight (tensor m) (fun x => live (physicalMissing x))
        (fun x => by unfold live; split <;> norm_num) hZ) (independentReports K)).w y =
      (∏ i,(mixedLaw (m i) (K i)).w (y i))*
        Channel.Z (List.ofFn (fun i => lawLetter (bayesReport (m i) (K i) (y i))))/
        Channel.Z (List.ofFn (lawLetter ∘ m)) := by
  rw [product_legal_report_likelihood m K _ _ hZ y hy,actual_word_valid,actual_word_valid]
  rfl

end Response.ERLower

#print axioms Response.ERLower.actual_word_valid
#print axioms Response.ERLower.star_valid_report
