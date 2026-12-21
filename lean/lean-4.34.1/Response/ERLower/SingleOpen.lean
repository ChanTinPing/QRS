module

public import Response.ERLower.SingleCertified
public import Response.SATGraph.OpenReport
@[expose] public section

/-! A free omitted letter is reported after the real attachment.
Bayes's test uses the same calibrated old-hole rows as the entropy
price and is paid by the original packet likelihood, also at zero. -/
open scoped Classical
open Finset Fintype Real Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.ERLower
open Response.SATGraph

variable {A I S L W U V Q E : Type} {rev : A → A} {h k : ℕ}
  [Fintype A] [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V]
  [Fintype Q] [Fintype E] [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h) (p : Probe.Law A)

namespace SingleWindowData

theorem predicted_open (B : Packet A Q k) (g : Q → E) (f : UnitTest E)
    (T : ℕ) {ρ p₀ ε C : ℝ} (near : M.RelativeStock p ρ)
    (hρ : 0≤ρ) (h₀ : 0<p₀) (hp₀ : ∀ a,p₀≤p.w a)
    (hε : 0≤ε) (hC : 0≤C) (hc : ∀ a : Fin k → A,normalizer p.w a≤C) :
    let D := (card (S×A):ℝ)/card I
    4*ε^3*scan (uniform (S×A)) M.window.query
      (fun v => |B.actual g f M.window.table M.words v -
        B.predict g f p.w (M.entry p near hρ h₀ hp₀ v)|) T M.base ≤
      3*(C*(4*ε^3*T*(k*ρ+2*((k:ℝ)^2/card I))+
        k*(D+3*T*ε^4)) + 4*ε^3*(T*(C*(k*(ρ/(ρ+p₀)))))) := by
  let D := (card (S×A):ℝ)/card I
  have hp (a : A) : p.w a∈Set.Ioc (0:ℝ) 1 := ⟨h₀.trans_le (hp₀ a),max_one p a⟩
  have hr (q : Probe.Law W) : rowBound (M.entry p near hρ h₀ hp₀ q) :=
    fun i a => ⟨(M.centered p near hρ h₀ hp₀ q |>.row i).nonneg a,
      max_one ((M.centered p near hρ h₀ hp₀ q).row i) a⟩
  have h := B.predicted_scan g f M.window.table M.words (M.covered_pins) M.base p.w hp
    (M.entry p near hρ h₀ hp₀) hr (M.centered_entry p near hρ h₀ hp₀) (fun u => hc _) hε (T:=T)
  have hb := M.window.table.packet_tariff M.words B M.base p.w
    (T:=T) (K:=1) (r:=1) (fun w a => M.stock_read p near a w) hC hc hε (show 0≤D by positivity)
  simp only [Tables.charge,tariff,price,Real.log_one,abs_zero,add_zero,one_mul,mul_one] at hb
  dsimp only
  linarith only [h,hb]

end SingleWindowData
end Response.ERLower

#print axioms Response.ERLower.SingleWindowData.predicted_open
