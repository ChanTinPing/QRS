module

public import ERReverseBare
@[expose] public section

/-! Supported compressed stars are determined by their incoming bare
histories and the incoming warning word. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

theorem recover_word (j : Z l) (w : Star l (Tag H.J k) k j)
    (hw : (stars hk H.ν H.U H.build j).w w ≠ 0) :
    w = record (fun i => (w i).tag.2.1)
      (buildOut (H.build j) (fun i => (w i).tag.2.1)) (fun i => (w i).incoming) := by
  by_contra fail
  have zero (u : Fin (j.val+1) → H.J) (x : Inputs (j.val+1)) :
      (marked hk x u (buildOut (H.build j) u)).w w = 0 := by
    change (∑ z, (conditional hk x).w z *
      (SATGraph.atom (record u (buildOut (H.build j) u) z)).w w) = 0
    apply sum_eq_zero
    intro z _
    have ne : record u (buildOut (H.build j) u) z ≠ w := by
      intro e
      apply fail
      rw [← e]
      rfl
    simp [SATGraph.atom,ne]
  exact hw (by simp only [stars,sample,zero,raw_const])

theorem star_injective (j : Z l) (x y : Star l (Letters hd hk H) k j)
    (hx : (actual hd hk H j).w x ≠ 0) (hy : (actual hd hk H j).w y ≠ 0)
    (letters : (fun i => (x i).incoming) = (fun i => (y i).incoming))
    (bare : ∀ i, (x i).tag.val.2.1 = (y i).tag.val.2.1) : x = y := by
  rw [actual,Stock.point] at hx hy
  let S := stars hk H.ν H.U H.build
  have eq : Stock.forgetWord hd S x = Stock.forgetWord hd S y := by
    refine (recover_word hk H j _ hx).trans (Eq.trans ?_ (recover_word hk H j _ hy).symm)
    simp only [Stock.forgetWord,bare,letters]
  exact (Stock.right_inv hd S x).symm.trans
    ((congrArg (Stock.mapWord hd S) eq).trans (Stock.right_inv hd S y))

#print axioms star_injective
end Response.ERLower.WordKernel
