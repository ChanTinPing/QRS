module

public import Response.Cube.RankReveal
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock

variable {X Y Z : Space} {d : ℕ} {K W : Finset (Edge d)} {t : ℝ}

def join (h : Disjoint K W) (x : K → ℝ) (y : W → ℝ) :=
  Equiv.piFinsetUnion (fun _ => ℝ) h (x,y)

theorem left (h : Disjoint K W) (x : K → ℝ) (y : W → ℝ) :
    restrict (Finset.subset_union_left : K ⊆ K ∪ W) (join h x y) = x := by
  funext i
  exact Equiv.piFinsetUnion_left (fun _ => ℝ) h i.property _

theorem right (h : Disjoint K W) (x : K → ℝ) (y : W → ℝ) :
    restrict (Finset.subset_union_right : W ⊆ K ∪ W) (join h x y) = y := by
  funext i
  exact Equiv.piFinsetUnion_right (fun _ => ℝ) h i.property _

theorem active_join (h : Disjoint K W) (x : K → ℝ) (y : W → ℝ) :
    join h x y ∈ activeAll (K ∪ W) t ↔ x ∈ activeAll K t ∧ y ∈ activeAll W t := by
  rw [active_iff,active_iff,active_iff]
  constructor
  · intro a
    constructor
    · intro i
      rw [← left h x y]
      exact a _
    · intro i
      rw [← right h x y]
      exact a _
  · rintro ⟨a,b⟩ ⟨i,hi⟩
    unfold join
    rcases Finset.mem_union.mp hi with u|u
    · rw [Equiv.piFinsetUnion_left _ h u]
      exact a _
    · rw [Equiv.piFinsetUnion_right _ h u]
      exact b _

/-- The next ideal factor is still outside the tested coordinates.
The residual event can include arbitrary earlier failures. -/
structure Unread (a : Layout X Y K) (W : Finset (Edge d)) (Z : Space) where
  read : Y.Ω → W → ℝ
  rest : Y.Ω → Z.Ω
  law : Draw Y (pair (clocks W) Z) (fun y => (read y,rest y))
  keep : Set Z.Ω
  meas : MeasurableSet keep
  unused : a.event = rest ⁻¹' keep

namespace Unread
variable {a : Layout X Y K} (u : Unread a W Z)

def active (t : ℝ) := (fun x => u.read (a.other x)) ⁻¹' activeAll W t

theorem active_meas' (t : ℝ) : MeasurableSet (u.active t) :=
  (active_meas W t).preimage (u.law.measurable.fst.comp a.law.measurable.snd)

def grow (h : Disjoint K W) : Layout X Z (K ∪ W) where
  times x := join h (a.times x) (u.read (a.other x))
  other x := u.rest (a.other x)
  law := ((measurePreserving_piFinsetUnion h (fun _ => uniform)).prod
    (MeasurePreserving.id Z.μ)).comp
      ((measurePreserving_prodAssoc (clocks K).μ (clocks W).μ Z.μ).symm.comp
        (((MeasurePreserving.id (clocks K).μ).prod u.law).comp a.law))
  event := u.keep
  meas := u.meas

def fail (t : ℝ) : Layout X Y K :=
  {a with event := a.event ∩ (u.read ⁻¹' activeAll W t)ᶜ
          meas := a.meas.inter ((active_meas W t).preimage u.law.measurable.fst).compl}

theorem fail_eq (B : Set (K → ℝ)) (t : ℝ) :
    a.condition B \ u.active t = (u.fail t).condition B := by
  ext x
  exact and_assoc

theorem grow_eq (h : Disjoint K W) (ρ : Ranking K) (t : ℝ) :
    a.condition (bin t ρ) ∩ u.active t =
      (u.grow h).condition (refinement Finset.subset_union_left ρ t) := by
  ext x
  change ((a.times x ∈ activeAll K t ∧ a.times x ∈ orderedBy ρ) ∧ a.other x ∈ a.event) ∧
    u.read (a.other x) ∈ activeAll W t ↔
    (join h (a.times x) (u.read (a.other x)) ∈ activeAll (K ∪ W) t ∧
      restrict Finset.subset_union_left (join h (a.times x) (u.read (a.other x))) ∈
        orderedBy ρ) ∧ u.rest (a.other x) ∈ u.keep
  rw [active_join,left,u.unused]
  simp only [mem_preimage]
  tauto

theorem rate (B : Set (K → ℝ)) (hb : MeasurableSet B) (ht : 0 ≤ t) (hi : t ≤ 1) :
    X.μ.real (a.condition B ∩ u.active t) =
      t^W.card * X.μ.real (a.condition B) := by
  let A := u.read ⁻¹' activeAll W t
  have m : MeasurableSet A := (active_meas _ _).preimage u.law.measurable.fst
  have e : a.condition B ∩ u.active t =
      (fun x => (a.times x,a.other x)) ⁻¹' (B ×ˢ (A ∩ a.event)) := by
    ext x
    change (a.times x ∈ B ∧ a.other x ∈ a.event) ∧ a.other x ∈ A ↔
      a.times x ∈ B ∧ (a.other x ∈ A ∧ a.other x ∈ a.event)
    tauto
  have k : Y.μ.real a.event = Z.μ.real u.keep := by
    rw [u.unused]
    have r : Draw Y Z u.rest := measurePreserving_snd.comp u.law
    exact r.measureReal_preimage u.meas.nullMeasurableSet
  have g : Y.μ.real (A ∩ a.event) = t^W.card * Z.μ.real u.keep := by
    rw [u.unused]
    change Y.μ.real ((fun y => (u.read y,u.rest y)) ⁻¹' (activeAll W t ×ˢ u.keep)) = _
    rw [u.law.measureReal_preimage ((active_meas _ _).prod u.meas).nullMeasurableSet,
      rect,active_mass W ht hi]
  rw [e,a.law.measureReal_preimage (hb.prod (m.inter a.meas)).nullMeasurableSet,
    rect,g,a.separate hb,k]
  ring

theorem split (ρ : Ranking K) {D : Cell X} (state : D.set = a.condition (bin t ρ))
    (ht : 0 < t) (hi : t < 1) (size : W.card = 3) :
    ∃ L R : Cell X, D.Fork L R (t^3) ∧ L.set = D.set ∩ u.active t ∧
      R.set = (u.fail t).condition (bin t ρ) := by
  have p := u.rate _ (bin_meas t ρ) ht.le hi.le
  rw [← state,size] at p
  have yes : 0 < X.μ.real (D.set ∩ u.active t) := p.symm ▸ mul_pos (pow_pos ht _) D.pos
  have no : 0 < X.μ.real (D.set \ u.active t) := by
    have e := measureReal_inter_add_sdiff (μ:=X.μ) (s:=D.set) (u.active_meas' t)
    have l := pow_lt_one₀ ht.le hi (show (3:ℕ) ≠ 0 by decide)
    linarith [mul_lt_mul_of_pos_right l D.pos]
  refine ⟨⟨_,D.meas.inter (u.active_meas' t),yes⟩,⟨_,D.meas.inter (u.active_meas' t).compl,no⟩,
    ⟨?_,?_,p⟩,rfl,?_⟩
  · exact Set.disjoint_left.mpr fun _ a b => b.2 a.2
  · exact Filter.EventuallyEqSet.of_eq (inter_union_sdiff _ _).symm
  · change D.set \ u.active t = _
    rw [state,u.fail_eq]

end Unread
end Response.Cube.Ideal.Clock
