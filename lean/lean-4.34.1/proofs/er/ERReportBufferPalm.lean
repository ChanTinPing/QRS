module

public import ERReportOriginalPalm
public import ERShorter
@[expose] public section

/-! The original shortened entropy row, not a substitute independent
report law, has the required actual physical-tag concentration. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Profile Response.ER.Probe
open Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} {k n l m h : ℕ}
  {hd : 0 < d} {stars : Stars l A k} {rev : A → A} {r : ℝ}

theorem buffer_public_frequency (b : Buffer hd stars rev n m h r)
    (G : Input l A k n → Finset (Slots (n*B l)))
    {η p₀ : ℝ} (hp₀ : ∀ a, p₀ ≤ (marginal hd stars).w a) (hη : η < p₀)
    (hn : 0 ≤ η) (hh : 0 < h) (hscale : r ≤ (h:ℝ)*η) :
    avg b.trial.original (fun x =>
      |(∑ i ∈ G (b.trial.raw x), if (b.trial.state x).Hole i then (1:ℝ) else 0) / (2*h:ℕ) -
        ((G (b.trial.raw x)).card:ℝ) / Fintype.card (Slots (n*B l))|) ≤
      (Fintype.card A:ℝ) * Real.sqrt (2*h:ℕ) / (2*h:ℕ) + (η + η)/(p₀ - η) := by
  have hH : 0 < 2*h := by positivity
  let nz : NeZero (2*h) := ⟨hH.ne'⟩
  have scale : 2*r ≤ (2*h:ℝ)*η := by linarith only [hscale]
  refine original_stage_public_frequency b.trial (marginal hd stars) G hp₀ hη hn hn hH ?_
    (b.near scale)
  intro z a
  have hM : (0:ℝ) < Fintype.card (Slots (n*B l)) := by
    simp only [Slots,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    have hB : (0:ℝ) < B l := by exact_mod_cast B_pos l
    have hnr : (0:ℝ) < n := by exact_mod_cast b.blocks
    positivity
  rw [div_sub' hM.ne',abs_div,abs_of_pos hM,div_le_iff₀ hM]
  have he (x : Input l A k n) :
      Fintype.card (Slots (n*B l)) = 2*(n*B l) := by
    simp [Slots,Nat.mul_comm]
  rw [he z.val.1]
  change _ ≤ _
  have e := z.property.1 a
  refine e.trans ?_
  have hsize : (h:ℝ) ≤ Fintype.card (Slots (n*B l)) := by
    rw [b.trial.size]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) h]
  rw [he z.val.1] at hsize
  exact hscale.trans ((mul_le_mul_of_nonneg_right hsize hn).trans_eq (mul_comm _ _))

theorem shorter_buffer_public_frequency (b : Buffer hd stars rev n m h r) (hm : B l < m)
    (G : Input l A k n → Finset (Slots (n*B l)))
    {η p₀ : ℝ} (hp₀ : ∀ a, p₀ ≤ (marginal hd stars).w a) (hη : η < p₀)
    (hn : 0 ≤ η) (hscale : r ≤ (h:ℝ)*η) :
    let stage := (b.shorter hm).trial
    avg stage.original (fun x =>
      |(∑ i ∈ G (stage.raw x), if (stage.state x).Hole i then (1:ℝ) else 0) / (2*(h+B l):ℕ) -
        ((G (stage.raw x)).card:ℝ) / Fintype.card (Slots (n*B l))|) ≤
      (Fintype.card A:ℝ) * Real.sqrt (2*(h+B l):ℕ) / (2*(h+B l):ℕ) + (η + η)/(p₀ - η) := by
  have hb : 0 < h+B l := by have := B_pos l; omega
  have hh : (h:ℝ) ≤ ((h+B l:ℕ):ℝ) := by exact_mod_cast (Nat.le_add_right h (B l))
  exact buffer_public_frequency (b.shorter hm) G hp₀ hη hn hb
    (hscale.trans (mul_le_mul_of_nonneg_right hh hn))

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.shorter_buffer_public_frequency
