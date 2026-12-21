module

public import Response.Cube.Starts
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
variable {d : ℕ} {K W : Finset (Edge d)} {X Y A B R Z : Space}

/-- A product of all still accessible independent branches and a
residual space on which all earlier negative constraints are stored. -/
structure Pool (a : Layout X Y K) (B Z : Space) where
  take : Y.Ω → B.Ω
  rest : Y.Ω → Z.Ω
  law : Draw Y (pair B Z) (fun y => (take y,rest y))
  keep : Set Z.Ω
  meas : MeasurableSet keep
  unused : a.event = rest ⁻¹' keep

abbrev trivialTail : Space :=
  { Ω := ℝ, ms := inferInstance, μ := Measure.dirac (0:ℝ), prob := inferInstance }

namespace Pool
variable {a : Layout X Y K}

def full (h : a.event = univ) : Pool a Y trivialTail where
  take := id
  rest _ := 0
  law := ⟨measurable_id.prodMk measurable_const,(Measure.prod_dirac _).symm⟩
  keep := univ
  meas := MeasurableSet.univ
  unused := h

def split {a : Layout X (pair B Z) K} (E : Set Z.Ω)
    (he : MeasurableSet E) (h : a.event = Set.univ ×ˢ E) : Pool a B Z where
  take := Prod.fst
  rest := Prod.snd
  law := MeasurePreserving.id _
  keep := E
  meas := he
  unused := by rw [h]; ext p; simp

def rearrange (p : Pool a B Z) {g : B.Ω → R.Ω} (h : Draw B R g) : Pool a R Z where
  take := g ∘ p.take
  rest := p.rest
  law := (h.prod (MeasurePreserving.id Z.μ)).comp p.law
  keep := p.keep
  meas := p.meas
  unused := p.unused

def clocksFrom (p : Pool a (pair (clocks W) R) Z) : Unread a W (pair R Z) where
  read y := (p.take y).1
  rest y := ((p.take y).2,p.rest y)
  law := (measurePreserving_prodAssoc (clocks W).μ R.μ Z.μ).comp p.law
  keep := univ ×ˢ p.keep
  meas := MeasurableSet.univ.prod p.meas
  unused := by rw [p.unused]; ext y; simp

def onSuccess (p : Pool a (pair (clocks W) R) Z) (h : Disjoint K W) :
    Pool (p.clocksFrom.grow h) R Z := split p.keep p.meas rfl

def onFailure (p : Pool a (pair (clocks W) R) Z) (t : ℝ) :
    Pool (p.clocksFrom.fail t) R (pair (clocks W) Z) where
  take y := (p.take y).2
  rest y := ((p.take y).1,p.rest y)
  law := (turn (clocks W) R Z).comp p.clocksFrom.law
  keep := (activeAll W t)ᶜ ×ˢ p.keep
  meas := (active_meas W t).compl.prod p.meas
  unused := by
    change a.event ∩ _ = _
    rw [p.unused]
    ext y
    exact and_comm

def collect (p : Pool a (pair (iid 3 (timed A)) R) Z) (f : W ≃ Fin 3) :
    Pool a (pair (clocks W) (pair (iid 3 A) R)) Z :=
  p.rearrange (g:=fun x => ((fun i => (x.1 (f i)).1),(fun i => (x.1 i).2),x.2))
    ((measurePreserving_prodAssoc (clocks W).μ (iid 3 A).μ R.μ).comp
      ((((reindex f).prod (MeasurePreserving.id (iid 3 A).μ)).comp
        (measurePreserving_arrowProdEquivProdArrow ℝ A.Ω (Fin 3) (fun _ => uniform)
          (fun _ => A.μ))).prod (MeasurePreserving.id R.μ)))

theorem collect_times (p : Pool a (pair (iid 3 (timed A)) R) Z)
    (f : W ≃ Fin 3) (x : X.Ω) (i : W) :
    (p.collect f).clocksFrom.read (a.other x) i = ((p.take (a.other x)).1 (f i)).1 := rfl

end Pool
end Response.Cube.Ideal.Clock
