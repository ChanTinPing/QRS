module

public import Response.Cube.Receipt
public import Response.Cube.Projection
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
open Forest

variable {d n k : ℕ} {K W : Finset (Edge d)} {x : K → ℝ} {t : ℝ}
    {B : W → RowData d n (d-1)} {z : (sample d n).Ω}

def selectRoot (z : (sample d n).Ω) (i : Bool) : (root d n).X.Ω :=
  if i then z.2 else z.1

def cleanRoot (z : (sample d n).Ω) :=
  ∀ i, 0 < (selectRoot z i).1 ∧ goodRows d n (d-1) (selectRoot z i).2

theorem clean_ae (d n : ℕ) : ∀ᵐ z ∂(sample d n).μ, cleanRoot z := by
  have one : ∀ᵐ y ∂(root d n).X.μ, 0 < y.1 ∧ goodRows d n (d-1) y.2 := by
    have p : ∀ᵐ x ∂uniform, 0 < x := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with x hx
      exact hx.1
    have a : Draw (root d n).X coin Prod.fst := measurePreserving_fst
    have b : Draw (root d n).X (Route.rows d n) Prod.snd := measurePreserving_snd
    exact (a.quasiMeasurePreserving.ae p).and
      (b.quasiMeasurePreserving.ae (rows_ae _ (tree_ae d n)))
  have a : Draw (sample d n) (root d n).X Prod.fst := measurePreserving_fst
  have b : Draw (sample d n) (root d n).X Prod.snd := measurePreserving_snd
  filter_upwards [a.quasiMeasurePreserving.ae one,b.quasiMeasurePreserving.ae one] with z u v
  intro i
  cases i
  · exact u
  · exact v

structure Rooted (z : (sample d n).Ω) (x : K → ℝ) (B : W → RowData d n (d-1)) (k : ℕ) where
  side : W → Bool
  inj : Function.Injective side
  cover : ∀ i, (∃ e, side e = i) ↔ i = false ∨ k ≠ 1
  clock : ∀ e, value x e.val = (selectRoot z (side e)).1
  slots : ∀ e, (B e).slots = (selectRoot z (side e)).2

theorem selected_live (live : z ∈ Forest.live d n t) (i : Bool) :
    (selectRoot z i).1 ≤ t := by
  cases i
  · exact live.1
  · exact live.2

theorem Rooted.success (r : Rooted z x B k) (live : z ∈ Forest.live d n t) :
    mergeClear B x t ↔ z ∈ accepted d n k t := by
  have e : mergeClear B x t ↔ ∀ f, selectRoot z (r.side f) ∈ (root d n).atTime t := by
    unfold mergeClear RowData.clearTo
    apply forall_congr'
    intro f
    rw [r.clock,r.slots,min_eq_left (selected_live live _),Route.clear_pass]
    exact ⟨fun h => ⟨selected_live live _,h⟩,fun h => h.2⟩
  rw [e]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (r.cover false).mpr (.inl rfl)
    refine ⟨by simpa [hf,selectRoot] using h f,?_⟩
    split
    · exact live.2
    · rename_i ne
      obtain ⟨a,ha⟩ := (r.cover true).mpr (.inr ne)
      simpa [ha,selectRoot] using h a
  · intro h f
    cases hs : r.side f
    · exact h.1
    · have ne := ((r.cover true).mp ⟨f,hs⟩).resolve_left (by decide)
      simpa [selectRoot,ne] using h.2

theorem Rooted.over (r : Rooted z x B k) (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1)
    (live : z ∈ Forest.live d n t) (clean : cleanRoot z) {a : ℝ}
    (receipt : Receipt x t B a) :
    a ≤ counts hd ht hi (rowsOf z) := by
  have pos (f : W) : 0 < value x f.val := by rw [r.clock]; exact (clean _).1
  have reg (f : W) : goodRows d n (d-1) (B f).slots := by rw [r.slots]; exact (clean _).2
  refine (receipt.bound hd (by omega) (by omega) pos reg).trans
    (root_count hd ht hi _ r.side r.inj ?_ ?_)
  · intro e
    rw [r.slots]
    cases r.side e <;> rfl
  · intro e
    rw [r.clock]
    exact selected_live live _

end Response.Cube.Ideal.Clock
