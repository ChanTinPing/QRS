module

public import Response.SATSign.SchurBounds
@[expose] public section

namespace Response.SATSign.Schur

theorem range_map_sum_fin (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Fin.sum_univ_castSucc]
    simp

theorem sum_fin_cast (n : ℕ) (f : Fin n → ℚ) :
    (((∑ i, f i) : ℚ) : ℝ) = ∑ i, (f i : ℝ) := by exact Rat.cast_sum (α := ℝ) _ _

theorem dot_map_fin (f g : ℕ → ℚ) (n : ℕ) :
    dot ((List.range n).map f) ((List.range n).map g) = ∑ i : Fin n, f i.val*g i.val := by
  rw [dot,List.zipWith_map,List.zipWith_self,range_map_sum_fin]

theorem range_map_getD {f : ℕ → ℚ} {n k : ℕ} (hk : k<n) :
    ((List.range n).map f).getD k 0 = f k := by
  unfold List.getD
  simp [hk]

theorem list_eq_range_getD (L : List ℚ) (n : ℕ) (hn : L.length=n) :
    L = (List.range n).map (fun k => L.getD k 0) := by
  apply List.ext_getElem
  · simp [hn]
  · intro i hL hR
    simp [List.getElem_map,List.getElem_range,List.getD,hL]

end Response.SATSign.Schur
