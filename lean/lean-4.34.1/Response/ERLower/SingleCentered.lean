module

public import Response.ERLower.SingleStage
public import Response.SATGraph.Tariff
@[expose] public section

/-! The actual single-pool posterior is recalibrated on exactly the
same physical hole addresses; both packets read the same table.
The possibly growing entropy-clipping cap appears only in a log. -/
open scoped Classical
open Finset Fintype Real Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.ERLower
open Response.SATGraph

variable {A I S L W U V : Type} {rev : A → A} {h : ℕ}
  [Fintype A] [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h) (p : Probe.Law A)

namespace SingleWindowData

def RelativeStock (ρ : ℝ) : Prop :=
  ∀ w a, |((M.pool w).stock a:ℝ)/(card I:ℝ)-p.w a|≤ρ

def empirical (q : Probe.Law W) (i : I) : Probe.Law A :=
  push q (fun w => M.words w (M.numbering i))

theorem empirical_entry (q : Probe.Law W) (i : I) (a : A) :
    (M.empirical q i).w a=prob q (M.window.table.tests M.words (i,a)) := by
  unfold empirical push mix prob
  apply congrArg (avg q)
  funext w
  rfl

theorem stock_read {ρ : ℝ} (near : M.RelativeStock p ρ) (a : A) (w : W) :
    |available (M.window.table.tests M.words) a w-p.w a|≤ρ := by
  rw [Tables.available_eq _ _ _ (M.pool w) (M.window.shared w)]
  exact near w a

theorem empirical_upper {ρ : ℝ} (near : M.RelativeStock p ρ) (q : Probe.Law W) (a : A) :
    avg (uniform I) (fun i => (M.empirical q i).w a)≤p.w a+ρ := by
  simp only [empirical_entry,prob]
  rw [Probe.swap]
  have hh (w : W) : available (M.window.table.tests M.words) a w≤p.w a+ρ :=
    by linarith only [(abs_le.mp (M.stock_read p near a w)).2]
  exact (Probe.mono q hh).trans_eq (avg_const _ _)

variable {ρ p₀ : ℝ} (near : M.RelativeStock p ρ)
  (hρ : 0≤ρ) (h₀ : 0<p₀) (hp₀ : ∀ a,p₀≤p.w a)

def centered (q : Probe.Law W) : Centered (uniform I) p :=
  Centered.correct _ _ (M.empirical q) (ρ/(ρ+p₀))
    (Centered.Room.of_upper _ _ _ hρ h₀ hp₀ (M.empirical_upper p near q))

def entry (q : Probe.Law W) (i : I) (a : A) :=
  ((M.centered p near hρ h₀ hp₀ q).row i).w a

theorem centered_entry (q : Probe.Law W) (i : I) (a : A) :
    |prob q (M.window.table.tests M.words (i,a))-M.entry p near hρ h₀ hp₀ q i a|≤ρ/(ρ+p₀) := by
  rw [← M.empirical_entry]
  exact Centered.distance _ _ _ _ _ i a

variable {Q : Type} [Fintype Q] (B : Packet A Q h) {r C : ℝ}

theorem score_close (hp : ∀ a,0<p.w a) (hc : ∀ u : Fin h → A,normalizer p.w u≤C) (hr : 0<r)
    (q : Probe.Law W) :
    |M.window.table.score M.words B p.w q -
        B.readCost p.w (M.entry p near hρ h₀ hp₀ q)|≤recost h r C (ρ/(ρ+p₀)) := by
  let F (i : I) (a : A) := prob q (M.window.table.tests M.words (i,a))
  have hf : rowBound F := by
    intro i a
    change prob q (M.window.table.tests M.words (i,a))∈Set.Icc _ _
    rw [← M.empirical_entry]
    exact ⟨(M.empirical q i).nonneg a,max_one (M.empirical q i) a⟩
  have hb : rowBound (M.entry p near hρ h₀ hp₀ q) := fun i a =>
    ⟨(M.centered p near hρ h₀ hp₀ q |>.row i).nonneg a,max_one ((M.centered p near hρ h₀ hp₀ q).row i) a⟩
  change |B.readCost p.w F-B.readCost p.w (M.entry p near hρ h₀ hp₀ q)|≤_
  exact B.cost_change (fun a => ⟨hp a,max_one p a⟩) hc hf hb
    (fun i a => M.centered_entry p near hρ h₀ hp₀ q i a) hr

theorem scan_close (hp : ∀ a,0<p.w a) (hc : ∀ u : Fin h → A,normalizer p.w u≤C) (hr : 0<r)
    (T : ℕ) :
    |scan (uniform (S×A)) M.window.query (M.window.table.score M.words B p.w) T M.base -
      scan (uniform (S×A)) M.window.query
        (fun q => B.readCost p.w (M.entry p near hρ h₀ hp₀ q)) T M.base|≤T*recost h r C (ρ/(ρ+p₀)) := by
  refine (abs_scan _ _ _ _ _ _).trans ?_
  rw [← scan_const (uniform (S×A)) M.window.query T M.base]
  exact scan_mono _ _ _ _ _ _ (fun q => M.score_close p near hρ h₀ hp₀ B hp hc hr q)

def centeredTrial (T : ℕ) :=
  scan (uniform (S×A)) M.window.query
    (fun q => M.window.add.packet.readCost p.w (M.entry p near hρ h₀ hp₀ q) -
      M.window.repair.packet.readCost p.w (M.entry p near hρ h₀ hp₀ q)) T M.base

def rowError (H h T : ℕ) (ε D K r C ρ θ : ℝ) :=
  2*tariff H h T ε D K r C ρ+(4*ε^3)*(2*T*recost h r C θ)

theorem centered_bill (hp : ∀ a,0<p.w a) (T : ℕ) {ε D K : ℝ}
    (hε : 0≤ε) (hD : 0≤D) (hc : 0≤C)
    (hn : ∀ u : Fin h → A,normalizer p.w u≤C) (hr : 0<r) :
    M.window.bill (uniform (S×A)) p.w T ε D K r ≤
       4*ε^3 * M.centeredTrial p near hρ h₀ hp₀ T +
       rowError (card I) h T ε D K r C ρ (ρ/(ρ+p₀)) := by
  have a := M.scan_close p near hρ h₀ hp₀ M.window.add.packet hp hn hr T
  have b := M.scan_close p near hρ h₀ hp₀ M.window.repair.packet hp hn hr T
  have aa := M.window.table.packet_tariff M.words M.window.add.packet M.base p.w
    (K:=K) (r:=r) (T:=T) (fun w a => M.stock_read p near a w) hc hn hε hD
  have bb := M.window.table.packet_tariff M.words M.window.repair.packet M.base p.w
    (K:=K) (r:=r) (T:=T) (fun w a => M.stock_read p near a w) hc hn hε hD
  have h0 : 0≤4*ε^3 := by positivity
  unfold centeredTrial rowError
  rw [scan_sub]
  have a' := mul_le_mul_of_nonneg_left (abs_le.mp a).2 h0
  have b' := mul_le_mul_of_nonneg_left (abs_le.mp b).1 h0
  change 4*ε^3 * (scan (uniform (S×A)) M.window.query
      (M.window.table.score M.words M.window.add.packet p.w) T M.base -
      scan (uniform (S×A)) M.window.query (M.window.table.score M.words M.window.repair.packet p.w) T M.base) +
      M.window.table.charge M.words M.window.add.packet M.base p.w T ε D K r +
      M.window.table.charge M.words M.window.repair.packet M.base p.w T ε D K r ≤ _
  linarith only [a',b',aa,bb]

end SingleWindowData
end Response.ERLower

#print axioms Response.ERLower.SingleWindowData.centered_bill
