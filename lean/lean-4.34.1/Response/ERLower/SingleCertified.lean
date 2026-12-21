module

public import Response.ERLower.SingleCentered
@[expose] public section

/-! Put the same calibrated single-pool tariff into the actual
observed comparison and keep the deterministic stock scale explicit. -/
open scoped Classical
open Finset Fintype Real Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.ERLower
open Response.SATGraph

theorem center_error_scale (H h T : ℕ) {D ε K r C ρ θ : ℝ}
    (balance : D=(T:ℝ)*ε^4) :
    SingleWindowData.rowError H h T ε D K r C ρ θ =
      (4*ε^3*T) *
        (2*(price K r * (C*(h*ρ+2*((h:ℝ)^2/H)+h*ε))+r)+2*recost h r C θ) := by
  rw [balance]
  unfold SingleWindowData.rowError tariff
  ring

namespace SingleStage

variable {A Z Y S L : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype L]
  {rev : A → A} {m h H : ℕ}
  (B : SingleStage rev Z Y S m h H) (p : Probe.Law A)

def NearStock (ρ : ℝ) : Prop :=
  ∀ w a, |((B.state w).stock a:ℝ)/(H:ℝ)-p.w a|≤ρ

omit [Fintype L] in
theorem near_of_two_bands [NeZero H] {δ₁ δ₂ ρ : ℝ}
    (hw : ∀ z : B.Prefix, ∀ a,
      |((Pairing.blank rev (B.words z.val.1)).stock a:ℝ)-((2*m:ℝ)+H)*p.w a|≤δ₁)
    (hq : ∀ z : B.Prefix, ∀ a,
      |(Pairing.demand rev (Pairing.asks rev z.val.2) a:ℝ)-(2*m:ℝ)*p.w a|≤δ₂)
    (hδ : δ₁+δ₂≤H*ρ) : B.NearStock p ρ := by
  intro w a
  have ho : (0:ℝ)<H := by exact_mod_cast NeZero.pos H
  have hc := (Pairing.blank rev (B.tags w)).sew_stock w.2 B.hr a
  change Pairing.demand rev (Pairing.asks rev w.1.val.2) a+(B.state w).stock a=
    (Pairing.blank rev (B.words w.1.val.1)).stock a at hc
  have hr : ((B.state w).stock a:ℝ)-H*p.w a =
      (((Pairing.blank rev (B.words w.1.val.1)).stock a:ℝ)-((2*m:ℝ)+H)*p.w a) -
      ((Pairing.demand rev (Pairing.asks rev w.1.val.2) a:ℝ)-(2*m:ℝ)*p.w a) := by
    have he : (Pairing.demand rev (Pairing.asks rev w.1.val.2) a:ℝ)+(B.state w).stock a=
      (Pairing.blank rev (B.words w.1.val.1)).stock a := by exact_mod_cast hc
    linear_combination he
  rw [div_sub' ho.ne',abs_div,abs_of_pos ho,div_le_iff₀ ho,mul_comm ρ,hr]
  have h₁ := abs_le.mp (hw w.1 a)
  have h₂ := abs_le.mp (hq w.1 a)
  exact (abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩).trans hδ

variable [Fintype Y] [Nonempty S] [Nonempty A] [NeZero H]
  {U : Type} [Fintype U] (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)
  {ρ p₀ : ℝ}
  (near : B.NearStock p ρ) (hρ : 0≤ρ) (h₀ : 0<p₀) (hp₀ : ∀ a,p₀≤p.w a)

include near in
theorem window_near (y : B.Row) :
    (B.physical_window y u star layout).RelativeStock p ρ := by
  intro w a
  change |((B.state w.val).stock a:ℝ)/(card (Fin H):ℝ)-p.w a|≤ρ
  simpa only [Fintype.card_fin] using near w.val a

def calibratedPrice (T : ℕ) :=
  avg B.rowLaw (fun y => (B.physical_window y u star layout).centeredTrial p
    (B.window_near p u star layout near y) hρ h₀ hp₀ T)

theorem price_on_true_base (T : ℕ) {ε K C r : ℝ}
    (hε : 0≤ε) (hC : 0≤C) (hK : (H:ℝ)^h≤K) (hCK : C≤K)
    (hc : ∀ w : Fin h → A, normalizer p.w w≤C) (hr : 0<r) :
    let M := fun y => B.physical_window y u star layout
    4*ε^3*(∑ t ∈ range T,
      (Response.ER.Profile.entropy (announce B.rowLaw (fun y => y.val.1)
        (fun y => (M y).window.repaired (uniform (S×A)) t)) -
       Response.ER.Profile.entropy (announce B.rowLaw (fun y => y.val.1)
        (fun y => (M y).window.bigger (uniform (S×A)) t)))) ≤
      4*ε^3 * B.calibratedPrice p u star layout near hρ h₀ hp₀ T +
      SingleWindowData.rowError H h T ε ((card (S×A):ℝ)/H) K r C ρ (ρ/(ρ+p₀)) := by
  have hp (a : A) : 0<p.w a := h₀.trans_le (hp₀ a)
  have hpay := B.real_row_price u star layout p.w (fun a => ⟨hp a,max_one p a⟩)
    T hε hK (fun a => (hc _).trans hCK) (fun a => (hc _).trans hCK) hr
  let D := (card (S×A):ℝ)/H
  have ht := Probe.mono B.rowLaw (fun y =>
    (B.physical_window y u star layout).centered_bill p (B.window_near p u star layout near y)
      hρ h₀ hp₀ hp T (K:=K) hε (show 0≤D by positivity) hC hc hr)
  rw [Probe.add,Probe.scale,avg_const,Fintype.card_fin] at ht
  simp only [Fintype.card_fin] at hpay
  exact hpay.trans ht

end SingleStage
end Response.ERLower

#print axioms Response.ERLower.center_error_scale
#print axioms Response.ERLower.SingleStage.price_on_true_base
