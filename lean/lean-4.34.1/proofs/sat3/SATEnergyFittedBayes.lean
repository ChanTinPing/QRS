module

public import SATEnergyPortTruncation
public import SATEnergyPortPaid
public import SATEnergyPortReady
@[expose] public section

/-! The first half of Passage: no price, entropy bound or a priori
fixed point in the countable alphabet is used to pass the read. -/
noncomputable section
open scoped Classical ENNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport ReverseReport.PortHead CensusReturn
set_option maxHeartbeats 225000
set_option maxRecDepth 5000
variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ}
    {F : Filter (Witness e)} {Γ : SignedReports d}

theorem sample_paid {Y : Type} [Fintype Y] (m N : ℕ) (r : Frame Y)
    (code : SignedLiteralEdgeReport d → Bool × Y)
    (de : Bool × Y → Option (SignedLiteralEdgeReport d))
    (hsign : ∀ j, (code j).1 = j.1)
    (hdec : ∀ j b, de b = some j ↔ e j.2 < m ∧ code j = b)
    (v : ReportLaw r.colours) (hb : ReportLaw.Bary (newSample r).garden.p v)
    (hx : (newSample r).garden.Fixed v)
    (s : Bool) (g : ReadTest d) (hg : Lifted g)
    (U : Finset PortHead.Name) (T : ∀ z : PortHead.Name, Finset (Live d s z))
    (hs : ∀ z ∈ U, ∀ a : ↥(T z),
      0 < r.wordCount s (rawRead code ⟨z.1.1,a.val.val⟩) ∧
      ∀ k, e (a.val.val k).2 < m) :
    let u := fun b : r.colours => de b.val
    (∑ z ∈ U,charge (fun a : ↥(T z) => fun k : OtherSlots z.2 => a.val.val k.val)
      (fun a => a.val.val z.2)
      (fun a => (r.wordCount s (rawRead code ⟨z.1.1,a.val.val⟩) : ℝ) * (N : ℝ)⁻¹ /
        ∏ k : OtherSlots z.2, fibreWeight u (newSample r).garden.p.w (some (a.val.val k.val)))
      g (fun _ => cutLaw u (v s))) ≤
    3 * ((r.u:ℝ)/N) * ∫ q,g q ∂(cutLaw u (v (!s)) : Measure _) := by
  intro u
  let tags := fun z (a : ↥(T z)) => a.val.val
  have hv (z) (a : ↥(T z)) (k) :
      (if s then false else (code (tags z a k)).1) = z.1.2 k :=
    by rw [hsign]; exact congrFun (live_sign s z a.val) k
  have hi (z) : Function.Injective (tags z) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  have hd (z) (hz : z ∈ U) (a : ↥(T z)) (k) (b : r.colours) :
      u b = some (tags z a k) ↔ b.val = code (tags z a k) := by
    exact (hdec _ _).trans ((and_iff_right ((hs z hz a).2 k)).trans eq_comm)
  obtain ⟨f,hf⟩ := hg r.colours u
  exact r.paid u v hb hx f g hf s code
    U (fun z => ↥(T z)) tags hv hi hd (fun z hz a => (hs z hz a).1) N

theorem frame_read (x : Witness e) (s : Bool) (g : ReadTest d) (hg : Lifted g)
    (U : Finset PortHead.Name) (T : ∀ z : PortHead.Name, Finset (Live d s z))
    (hs : ∀ z ∈ U, ∀ a : ↥(T z), Fits s z x.toSize a.val) :
    (∑ z ∈ U,framePart x s z g (T z)) ≤ frameBudget x s g := by
  have he : x.reports (!s) = cutLaw x.toSize.letter (x.v s) := by
    simp only [Witness.reports,Bool.not_not]
  unfold framePart
  simp only [he]
  exact sample_paid (e:=e) x.toSize.m x.toSize.N x.toSize.sample
    (encode e x.toSize.m) (decode e) (fun _ => rfl) (decode_eq e)
    x.v x.bary x.fix s g hg U T hs

theorem fitted_bayes [NeBot F] (hk : Tendsto Witness.key F threeCutoff)
    (hr : Tendsto Witness.reports F (𝓝 Γ)) : CountableBayes d Γ := by
  refine bayes_from_finite hk hr ?_
  intro s g hg _ U T
  exact (fits_family s hk U T).mono fun x hx => frame_read x s g hg U T hx

#print axioms fitted_bayes
end Response.SATModel.EnergyBridge.WindowTrace
