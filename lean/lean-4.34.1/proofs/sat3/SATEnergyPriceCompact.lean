module

public import SATEnergyCountableBayes
public import SATEnergyPartialProjection
public import SATEnergyCountableUltrafilter
public import SATEnergyFixedWindowRedraw
@[expose] public section

/-! Fixed-depth projection passage on the *same* redrawn macro.
A counterexample is allowed to choose a different positive channel bound
at every cutoff. No compactness of those bounds is used. -/
noncomputable section
open scoped Classical ENNReal Topology
open Filter MeasureTheory Response.SATGraph Response.ER
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport CensusReturn Boundary
set_option Elab.async false
set_option maxHeartbeats 360000

variable {d : ℕ} (e : LiteralEdgeReport d ↪ ℕ)

def encode (m : ℕ) (j : SignedLiteralEdgeReport d) : Bool × Payload m :=
  (j.1,keepReport d e m j.2)

theorem encode_inj {m : ℕ} {j k : SignedLiteralEdgeReport d}
    (hj : e j.2 < m) (hk : e k.2 < m) (h : encode e m j = encode e m k) : j = k := by
  refine Prod.ext (congrArg (fun a : Bool × Payload m => a.1) h) (e.injective ?_)
  have ht := congrArg (fun a : Bool × Payload m => a.2.1.val) h
  apply Nat.add_right_cancel (show e j.2 + 1 = e k.2 + 1 from ?_)
  simpa only [encode,keepReport,dite_eq_left hj,dite_eq_left hk] using ht

def decode {m : ℕ} (a : Bool × Payload m) : Option (SignedLiteralEdgeReport d) :=
  if h : ∃ j : SignedLiteralEdgeReport d, e j.2 < m ∧ encode e m j = a then some h.choose else none

theorem decode_eq {m : ℕ} (j : SignedLiteralEdgeReport d) (a : Bool × Payload m) :
    decode e a = some j ↔ e j.2 < m ∧ encode e m j = a := by
  unfold decode
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun hj => hj ▸ h.choose_spec, fun ⟨hj,ha⟩ =>
      encode_inj _ h.choose_spec.1 hj (h.choose_spec.2.trans ha.symm)⟩
  next h => exact ⟨fun h' => False.elim (by contradiction), fun ha => (h ⟨j,ha⟩).elim⟩

structure Size where
  m : ℕ
  D : ℕ
  N : ℕ
  [hm : NeZero (MacroN d e m N)]
  hs : ActualProfileSlack d D N (keepReport d e m)
attribute [instance] Size.hm

namespace Size
variable {e} (x : Size e)
def F := Redraw.factory newDraw d e x.m x.D x.N x.hs

def letter (a : x.F.A) : Option (SignedLiteralEdgeReport d) :=
  decode e (m:=x.m) (show (fittedFrame d x.D x.N (keep_meas d e x.m) x.hs).colours from a).val
end Size

structure ReportData (F : PaperFactory density) where
  v : ReportLaw F.A
  bary : ReportLaw.Bary F.sampler.p v
  fix : F.sampler.Fixed v

structure PackedReport (S : Type) (g : S → PaperFactory density) where
  toSize : S
  data : ReportData (g toSize)

abbrev Witness := PackedReport (Size e) Size.F

namespace Witness
variable {e} (x : Witness e)
abbrev v := x.data.v
abbrev bary := x.data.bary
abbrev fix := x.data.fix
def key := (x.toSize.m,x.toSize.D,x.toSize.N)
def reports : SignedReports d := fun side => cutLaw x.toSize.letter (x.v (!side))
def cost : ℝ := x.toSize.F.sampler.weakScore x.v * density / x.toSize.F.u

theorem cost_le_iff (a : ℝ) :
    x.cost ≤ a ↔ x.toSize.F.sampler.weakScore x.v ≤ a * x.toSize.F.u / density := by
  have hu : (0:ℝ) < x.toSize.F.u := Nat.cast_pos.mpr (NeZero.pos _)
  exact (div_le_iff₀ hu).trans (le_div_iff₀ density_pos).symm
end Witness

def ValidBound (b : ℝ) : Prop :=
  0 < b ∧ ∀ μ : SAT.ChannelLaw, SAT.Calibrated prior μ → SAT.score rate μ < b

def FixedPrice (d : ℕ) (ε : ℝ) : Prop :=
  ∀ Γ : SignedReports d, CountableBayes d Γ → ∀ b : ℝ, ValidBound b → countableFee Γ ≤ b+ε

def Passage : Prop :=
  ∀ (F : Filter (Witness e)) [NeBot F] (Γ : SignedReports d),
    Tendsto Witness.key F threeCutoff → Tendsto Witness.reports F (𝓝 Γ) →
    CountableBayes d Γ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ w in F, w.cost ≤ countableFee Γ + η

theorem not_price {F : PaperFactory density} {ε : ℝ} (h : ¬Price F ε) :
    ∃ (b : ℝ) (v : ReportLaw F.A), ValidBound b ∧ ReportLaw.Bary F.sampler.p v ∧
      F.sampler.Fixed v ∧ ¬ F.sampler.weakScore v ≤ (b+ε)*F.u/density := by
  unfold Price at h
  obtain ⟨b,h⟩ := not_forall.mp h
  obtain ⟨hb,h⟩ := not_imp.mp h
  obtain ⟨hcal,h⟩ := not_imp.mp h
  obtain ⟨v,h⟩ := not_forall.mp h
  obtain ⟨hbar,h⟩ := not_imp.mp h
  obtain ⟨hfix,h⟩ := not_imp.mp h
  exact ⟨b,v,⟨hb,hcal⟩,hbar,hfix,by simpa only [add_zero] using h⟩

theorem compact_price {ε : ℝ} (he : 0 < ε)
    (hP : FixedPrice d (ε/2)) (hF : Passage e) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ (_hm : NeZero (MacroN d e m N)) (hs : ActualProfileSlack d D N (keepReport d e m)),
            Price (Redraw.factory newDraw d e m D N hs) ε := by
  let Bad := {w : Witness e // ∃ b, ValidBound b ∧ b+ε < w.cost}
  by_contra hn
  have hf : ∃ᶠ m : ℕ in atTop, ∃ᶠ D : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ∃ w : Bad, w.val.key = (m,D,N) := by
    simp only [not_eventually] at hn
    refine hn.mono (fun m hm => hm.mono (fun D hD => hD.mono (fun N hN => ?_)))
    obtain ⟨hm,h⟩ := not_forall.mp hN
    obtain ⟨hs,h⟩ := not_forall.mp h
    let x : Size e := {m:=m,D:=D,N:=N,hm:=hm,hs:=hs}
    change ¬Price x.F ε at h
    obtain ⟨b,v,hb,hbar,hfix,h⟩ := not_price (F:=x.F) h
    let w : Witness e := ⟨x,⟨v,hbar,hfix⟩⟩
    refine ⟨⟨w,b,hb,?_⟩,rfl⟩
    exact lt_of_not_ge (fun h' => h ((w.cost_le_iff _).mp h'))
  obtain ⟨F,hne,Γ,hk,hr⟩ := cofinal_compact (fun w : Bad => w.val.key) (fun w => w.val.reports) hf
  let G := F.map (fun w : Bad => w.val)
  have hk' : Tendsto Witness.key G threeCutoff := tendsto_map'_iff.mpr hk
  have hr' : Tendsto Witness.reports G (𝓝 Γ) := tendsto_map'_iff.mpr hr
  obtain ⟨hΓ,hc⟩ := hF G Γ hk' hr'
  have hlim : ∀ᶠ w : Bad in F, w.val.cost ≤ countableFee Γ + ε/2 :=
    eventually_map.mp (hc _ (half_pos he))
  obtain ⟨w,hw⟩ := hlim.exists
  obtain ⟨b,hb,hl⟩ := w.property
  linarith [hP Γ hΓ b hb]

#print axioms compact_price
end Response.SATModel.EnergyBridge.WindowTrace
