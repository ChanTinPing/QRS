module

public import Response.Regular.TwinForest
@[expose] public section

open Finset Response.ER Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.Twin
variable {V C S T L : Type}

theorem representatives (g : V → L) (B : Finset V) :
    ∃ j : V → V, (∀ v ∈ B, j v = v) ∧ (∀ v w, j v = j w → g w = g v) ∧
      ∀ v w, v ∉ B → w ∉ B → g v = g w → j v = j w := by
  let r := fun y : Set.range g => y.property.choose
  let j := fun v => if v ∈ B then v else r ⟨g v,v,rfl⟩
  have e (v) : g (j v) = g v := by
    unfold j
    split
    · rfl
    · exact (show ∃ x, g x = g v from ⟨v,rfl⟩).choose_spec
  refine ⟨j,fun v hv => by simp [j,hv],fun v w h => ?_,fun v w a b h => ?_⟩
  · rw [← e w,← e v, h]
  · simp only [j,ite_eq_right a,ite_eq_right b]
    exact congrArg r (Subtype.ext h)

theorem twin_assignment [Fintype V] {G : Net S V} {m : S → Option C}
    {h : V → Option C} {D : V → Bool → C} (H : G.Valid m h)
    (hr : ∀ i, G.rev i ≠ i) (d : TwoChoices G m h D)
    {g : V → L} (hg : Net.Stable g G m) (B : Finset V)
    (hb : ∀ i, G.residual m i → G.src i ∉ B) :
    ∃ (F : V → Bool → C) (j : V → V), (∀ v, samePair (D v) (F v)) ∧
      (∀ v ∈ B, j v = v) ∧ (∀ v w, j v = j w → g w = g v) ∧
      (∀ z : V → Bool, G.admissible m (fun v => F v (z (j v)))) := by
  let A := univ.filter fun v => ¬ G.exposed m v
  obtain ⟨F,e,proper⟩ := extend_pairs H hr d A (fun _ q => (mem_filter.mp q).2)
  obtain ⟨j,fix,same,agree⟩ := representatives g B
  refine ⟨F,j,e,fix,same,fun z => ?_⟩
  have ok (v : V) : G.allowed m v (F v (z (j v))) := by
    rcases e v with q|q
    · rw [q]; exact d.fits _ _
    · rw [q]; exact d.fits _ _
  refine ⟨ok,fun i eq => ?_⟩
  dsimp only at eq
  have r : G.residual m i := ⟨_,ok _,eq.symm ▸ ok _⟩
  by_contra neg
  have a : ¬ G.exposed m (G.src i) := fun h => neg ⟨h,Net.spread r h⟩
  have b : ¬ G.exposed m (G.dst i) := fun h =>
    a (by simpa using Net.spread (Net.reversed r) h)
  have active : G.active m A i := ⟨r,mem_filter.mpr ⟨mem_univ _,a⟩,
    mem_filter.mpr ⟨mem_univ _,b⟩⟩
  have t := agree _ _ (hb _ r) (hb _ (Net.reversed r)) (hg i r neg)
  exact proper i active (z (j (G.dst i))) (by rw [t] at eq; exact eq)

end Response.Regular.Twin
