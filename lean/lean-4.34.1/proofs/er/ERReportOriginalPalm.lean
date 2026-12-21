module

public import ERReportPalmFrequency
public import ERReportStock
public import Response.ERLower.SingleCertified
@[expose] public section

/-! Apply the real typed-pool concentration to SingleStage.original
itself, with its buffered prefix and true physical matching law. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed
variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S]
  {rev : A → A} {m h H : ℕ}

/-- Original guarded stage, before any optional restriction on a named
hole. Public groups can depend on the realized macro labels. -/
theorem original_stage_public_frequency
    (B : SingleStage rev Z Y S m h H) (p : Probe.Law A) (G : Z → Finset S)
    {ηN ηH p₀ : ℝ} (hp₀ : ∀ a, p₀ ≤ p.w a) (hN : ηN < p₀)
    (hηN : 0 ≤ ηN) (hηH : 0 ≤ ηH) (hH : 0 < H)
    (hn : ∀ z : B.Prefix, ∀ a,
      |((Pairing.blank rev (B.words z.val.1)).stock a:ℝ)/Fintype.card S - p.w a| ≤ ηN)
    (hh : B.NearStock p ηH) :
    avg B.original (fun x =>
      |(∑ i ∈ G (B.raw x), if (B.state x).Hole i then (1:ℝ) else 0) / H -
        ((G (B.raw x)).card:ℝ) / Fintype.card S|) ≤
      (Fintype.card A:ℝ) * Real.sqrt (H:ℝ) / H + (ηH + ηN)/(p₀ - ηN) := by
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hM : 0 < (Fintype.card S:ℝ) := by rw [B.size]; positivity
  let δ := (ηH + ηN)/(p₀ - ηN)
  have hδ : 0 ≤ δ := div_nonneg (add_nonneg hηH hηN) (sub_pos.mpr hN).le
  let f (z : B.Prefix) (P : Pairing rev (B.words z.val.1)) : ℝ :=
    |(∑ i ∈ G z.val.1, if P.Hole i then (1:ℝ) else 0) / H -
      ((G z.val.1).card:ℝ) / Fintype.card S|
  change avg B.original (fun x => f x.1 (B.state x)) ≤ _
  rw [B.original_write]
  conv_rhs => rw [← avg_const (select _ _ B.positive) ((Fintype.card A:ℝ) * Real.sqrt (H:ℝ) / H + (ηH + ηN)/(p₀ - ηN))]
  apply Probe.mono
  intro z
  let x : B.Hidden := ⟨z,B.canonicalPrefix z⟩
  let k (a : A) := (B.state x).stock a
  have hcompat : Nonempty (Pool rev (B.words z.val.1) k) := ⟨⟨B.state x,rfl⟩⟩
  have heq (a : A) : Fintype.card (Col (B.words z.val.1) a) =
      (Pairing.blank rev (B.words z.val.1)).stock a := by
    rw [show (Pairing.blank rev (B.words z.val.1)).stock a = Fintype.card
      {i // B.words z.val.1 i = a ∧ (Pairing.blank rev (B.words z.val.1)).Hole i} by rfl]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i =>
      (and_iff_left (show (Pairing.blank rev (B.words z.val.1)).Hole i from fun _ => id)).symm))
  have ratio (a : A) (_ : Nonempty (Col (B.words z.val.1) a)) :
      |(k a:ℝ)/Fintype.card (Col (B.words z.val.1) a) - (H:ℝ)/Fintype.card S| ≤
        (H:ℝ)/Fintype.card S * δ := by
    rw [heq]
    exact (hole_stock_relative hM hH' hN (hp₀ a) (hn z a) (hh x a)).2
  refine (publicGroup_frequency (k:=k) B.hr (G z.val.1) hH' ratio).trans ?_
  have vle (a : A) : k a ≤ H := by
    rw [← B.holes_correct x]
    exact Fintype.card_le_of_injective (fun i : {s // B.tags x s = a ∧ (B.state x).Hole s} =>
      (⟨i.val,i.property.2⟩ : {s // (B.state x).Hole s}))
      (fun _ _ e => Subtype.ext
        (congrArg (fun j : {s // (B.state x).Hole s} => j.val) e))
  have hp : (∑ a, Real.sqrt (k a : ℝ)) ≤ (Fintype.card A:ℝ) * Real.sqrt (H:ℝ) := by
    refine (sum_le_sum (g := fun _ => Real.sqrt (H:ℝ)) (fun a (_ : a ∈ (univ : Finset A)) => Real.sqrt_le_sqrt ?_)).trans_eq ?_
    · exact_mod_cast vle a
    · simp
  refine add_le_add (div_le_div_of_nonneg_right hp hH'.le) ?_
  apply (mul_le_mul_of_nonneg_right _ hδ).trans_eq (one_mul δ)
  exact (div_le_iff₀ hM).mpr (by rw [one_mul]; exact_mod_cast Finset.card_le_univ (G z.val.1))

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.original_stage_public_frequency
