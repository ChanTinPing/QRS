module

public import Response.SAT.Paint
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Green
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {f g : X → X} {w : X → ℝ}
    (ρ : Measure Y) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

-- Keep the original exported finite-measure hypotheses.
set_option linter.unusedSectionVars false in
theorem left_part (hf : Measurable f) (hw : Measurable w) :
    (part ν f w).prod ρ = part (ν.prod ρ) (Prod.map f id) (fun z => w z.1) := by
  unfold part byWeight
  rw [← prod_withDensity_left hw.ennreal_ofReal,
    ← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]

set_option linter.unusedSectionVars false in
theorem right_part (hf : Measurable f) (hw : Measurable w) :
    ρ.prod (part ν f w) = part (ρ.prod ν) (Prod.map id f) (fun z => w z.2) := by
  unfold part byWeight
  rw [← prod_withDensity_right hw.ennreal_ofReal,
    ← Measure.map_prod_map _ _ measurable_id hf,Measure.map_id]

theorem Split.left (h : Split μ ν f g w) :
    Split (μ.prod ρ) (ν.prod ρ) (Prod.map f id) (Prod.map g id) (fun z => w z.1) := by
  refine ⟨h.mf.prodMap measurable_id,h.mg.prodMap measurable_id,h.mw.comp measurable_fst,
    fun z => h.rng z.1,?_⟩
  have := finite_part (ν := ν) f (show Measurable (fun x => 1-w x) from measurable_const.sub h.mw) (fun z => flip_unit (h.rng z))
  have := finite_part (ν := ν) g h.mw h.rng
  rw [h.law,Measure.add_prod,left_part ρ h.mf (show Measurable (fun x => 1-w x) from measurable_const.sub h.mw),left_part ρ h.mg h.mw]

theorem Split.right (h : Split μ ν f g w) :
    Split (ρ.prod μ) (ρ.prod ν) (Prod.map id f) (Prod.map id g) (fun z => w z.2) := by
  refine ⟨measurable_id.prodMap h.mf,measurable_id.prodMap h.mg,h.mw.comp measurable_snd,
    fun z => h.rng z.2,?_⟩
  have := finite_part (ν := ν) f (show Measurable (fun x => 1-w x) from measurable_const.sub h.mw) (fun z => flip_unit (h.rng z))
  have := finite_part (ν := ν) g h.mw h.rng
  rw [h.law,Measure.prod_add,right_part ρ h.mf (show Measurable (fun x => 1-w x) from measurable_const.sub h.mw),right_part ρ h.mg h.mw]
def diff (f g : X → X) (w F : X → ℝ) (x : X) := pick f g w F x-F x

omit [IsFiniteMeasure ν] in
theorem Split.delta (h : Split μ ν f g w) {F : X → ℝ} (hF : Measurable F)
    (hi : Integrable F μ) (hj : Integrable F ν) :
    Integrable (diff f g w F) ν ∧
    (∫ x, diff f g w F x ∂ν) = (∫ x, F x ∂μ) - ∫ x, F x ∂ν := by
  obtain ⟨hl,he⟩ := h.pull hF hi
  refine ⟨hl.sub hj,?_⟩
  rw [← he,← integral_sub hl hj]
  rfl

omit [IsFiniteMeasure ν] in
theorem Split.meas (h : Split μ ν f g w) {F : X → ℝ} (hF : Measurable F) :
    Measurable (diff f g w F) :=
  (((measurable_const.sub h.mw).mul (hF.comp h.mf)).add (h.mw.mul (hF.comp h.mg))).sub hF

abbrev Scene (Y : Type) := Y × Input × Input

def showAt (F : Scene Y → ℝ) (z : Scene Y) (u v : ER.UnitInterval) :=
  F (z.1,(z.2.1.1,u),(z.2.2.1,v))

def deltaPair (F : Scene Y → ℝ) (z : Scene Y) :=
  let step := fun v =>
    (1-weight z.2.1)*showAt F z End.off v +
      weight z.2.1*showAt F z fullValue v - showAt F z z.2.1.2 v
  (1-weight z.2.2)*step End.off + weight z.2.2*step fullValue - step z.2.2.2

def draw (ρ : Measure Y) (M N : ChannelLaw) := ρ.prod (coupled M N)

variable {σ : ER.Law} {M N : ChannelLaw}

theorem split_twice (hm : Calibrated σ M) (hn : Calibrated σ N)
    (hb : ∀ᵐ p ∂M.toMeasure, End.bit p.2.val)
    {F : Scene Y → ℝ} (hF : Measurable F)
    (h₁ : Integrable F (draw ρ M M)) (h₂ : Integrable F (draw ρ N M))
    (h₃ : Integrable F (draw ρ M N)) (h₄ : Integrable F (draw ρ N N)) :
    Integrable (deltaPair F) (draw ρ N N) ∧
    (∫ z, deltaPair F z ∂draw ρ N N) =
      ((∫ z, F z ∂draw ρ M M)-(∫ z, F z ∂draw ρ N M)) -
      ((∫ z, F z ∂draw ρ M N)-(∫ z, F z ∂draw ρ N N)) := by
  have h := binary_split hm hn hb
  have a := (h.left M.toMeasure).right ρ
  have b := (h.left N.toMeasure).right ρ
  have c := (h.right N.toMeasure).right ρ
  obtain ⟨ha,ha'⟩ := a.delta hF h₁ h₂
  obtain ⟨hb,hb'⟩ := b.delta hF h₃ h₄
  obtain ⟨hc,hc'⟩ := c.delta (a.meas hF) ha hb
  rw [ha',hb'] at hc'
  exact ⟨hc,hc'⟩
end Response.SAT.Green
