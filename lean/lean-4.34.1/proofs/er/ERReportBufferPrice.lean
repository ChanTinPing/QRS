module

public import ERReportBufferPalm
public import ERReportPublicPrice
public import ERReportGuard
@[expose] public section

/-! The last frequency substitution is directly on the original guarded
stage, including a correlated comparison price from its same pinned
realization. No new posterior report sampled on a different base. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} {k n l m h : ℕ}
  {hd : 0 < d} {stars : Stars l A k} {rev : A → A} {r : ℝ}

def tagGroup (x : Input l A k n) (a : Σ j : Z l, Fin (j.val+1)) : Finset (Slots (n*B l)) :=
  univ.filter fun q => publicSlotTag x q = a

local instance [NeZero n] : NeZero (n*B l) := ⟨Nat.mul_ne_zero (NeZero.ne n) (B_pos l).ne'⟩

omit [Fintype A] in
theorem tagFraction_card [NeZero n] (x : Input l A k n) (a : Σ j : Z l, Fin (j.val+1)) :
    tagFraction x a = ((tagGroup x a).card:ℝ) / Fintype.card (Slots (n*B l)) := by
  unfold tagFraction
  simp only [avg,Probe.uniform,← mul_sum,tagGroup,card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,div_eq_mul_inv,mul_comm]

def visibleHoleFraction (b : Buffer hd stars rev n m h r)
    (a : Σ j : Z l, Fin (j.val+1)) (x : b.trial.Hidden) : ℝ :=
  (∑ i ∈ tagGroup (b.trial.raw x) a, if (b.trial.state x).Hole i then (1:ℝ) else 0) / (2*h:ℕ)

theorem actual_buffer_root_price (b : Buffer hd stars rev n m h r)
    (a : Σ j : Z l, Fin (j.val+1)) (F : b.trial.Hidden → ℝ)
    {η p₀ δ R : ℝ} (hp₀ : ∀ a, p₀ ≤ (marginal hd stars).w a) (hη : η < p₀)
    (hn : 0 ≤ η) (hh : 0 < h) (hscale : r ≤ (h:ℝ)*η)
    (hδ : exposure A l n m r ≤ δ) (hδ' : δ < 1) (hR : 0 ≤ R) (hF : ∀ x, |F x| ≤ R) :
    let σ := (tag hd l).w a.1 / ((a.1.val:ℝ)+1)
    |avg b.trial.original (fun x => visibleHoleFraction b a x * F x) -
      avg b.trial.original (fun x => σ * F x)| ≤
      R * ((Fintype.card A:ℝ) * Real.sqrt (2*h:ℕ) / (2*h:ℕ) + (η + η)/(p₀ - η) +
        (√(n:ℝ))⁻¹ + 2 * δ / (1-δ)) := by
  dsimp only
  let n0 : NeZero n := ⟨b.blocks.ne'⟩
  let σ := (tag hd l).w a.1 / ((a.1.val:ℝ)+1)
  let P := prefixLaw b.trial.q b.trial.requests m
  let f (z : Input l A k n × (Fin m → A)) := |tagFraction z.1 a - σ|
  let E := (Fintype.card A:ℝ) * Real.sqrt (2*h:ℕ) / (2*h:ℕ) + (η + η)/(p₀ - η)
  have hσ : σ ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg ((tag hd l).nonneg _) (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < (a.1.val:ℝ)+1)).mpr
      linarith only [max_one (tag hd l) a.1, Nat.cast_nonneg (α:=ℝ) a.1.val]
  have fBound (z : Input l A k n × (Fin m → A)) : |f z| ≤ 1 := by
    have ht := tagFraction_unit z.1 a
    unfold f
    rw [abs_abs]
    exact abs_le.mpr ⟨by linarith only [hσ.2, ht.1],by linarith only [hσ.1, ht.2]⟩
  have band : bad P b.trial.event ≤ δ :=
    (bands_bad hd stars rev b.invol b.sym b.blocks b.requests b.radius).trans hδ
  have switched := selectedPrefix_test_bias P b.trial.event f band hδ' fBound
  have hleft : avg b.trial.original (fun x => |tagFraction (b.trial.raw x) a - σ|) =
      avg (select P b.trial.event b.trial.positive) (fun x => f x.val) := by
    rw [SingleStage.original,avg_stacked]
    simp [P,f,SingleStage.raw,avg_const]
  have hright : avg P f = avg (inventory hd stars n) (fun x => |tagFraction x a - σ|) := by
    simp only [P,prefixLaw,avg_mix,avg_push,f,avg_const,Buffer.trial]
  have hp : avg b.trial.original (fun x => |tagFraction (b.trial.raw x) a - σ|) ≤
      (√(n:ℝ))⁻¹ + 2*δ/(1-δ) := by
    rw [hleft]
    rw [hright] at switched
    have hInv := tagFrequency_inventory (n:=n) hd stars a
    have hb := (le_abs_self _).trans switched
    linarith only [hInv,hb]
  have hg : avg b.trial.original (fun x =>
      |visibleHoleFraction b a x - tagFraction (b.trial.raw x) a|) ≤ E := by
    simpa only [E,visibleHoleFraction,tagFraction_card] using
      buffer_public_frequency b (fun x => tagGroup x a) hp₀ hη hn hh hscale
  refine (bounded_reweight_diff b.trial.original F (visibleHoleFraction b a) (fun _ => σ) hF).trans ?_
  apply mul_le_mul_of_nonneg_left _ hR
  refine (Probe.mono b.trial.original (fun x => abs_sub_le (visibleHoleFraction b a x)
    (tagFraction (b.trial.raw x) a) σ)).trans ?_
  rw [Probe.add]
  linarith only [hg,hp]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_buffer_root_price
