module

public import SATDotSchur2SparseScalar
public import SATSchurRanges
@[expose] public section

/-! The sparse certificate compares the same selected-prior response.
It modifies only the intermediate upper chordal envelope. -/
noncomputable section
namespace Response.SATSign.DotSparse2
open Set

private theorem convex_grid_bound {f : ℝ→ℝ} {S : Set ℝ} (hf : ConvexOn ℝ S f)
    {a : ℝ×ℝ} {bs : List (ℝ×ℝ)} (hO : nullGridOrdered a bs)
    (hS : ∀ k∈a::bs, k.1∈S) (hF : ∀ k∈a::bs, f k.1≤k.2)
    {y : ℝ} (hy : a.1≤y) (hReach : ∃ k∈a::bs, y≤k.1) :
    f y≤nullLinearGrid y a bs := by
  induction bs generalizing a with
  | nil =>
    obtain ⟨z,hz,hyz⟩ := hReach
    have hz' : z=a := List.mem_singleton.mp hz
    subst z
    rw [le_antisymm hyz hy, nullLinearGrid]
    exact hF a (by simp)
  | cons b bs ih =>
    change a.1<b.1 ∧ a.2≤b.2 ∧ nullGridOrdered b bs at hO
    by_cases hyb : y≤b.1
    · rw [nullLinearGrid, ite_eq_left hyb]
      let d := b.1-a.1
      let l := (b.1-y)/d
      let r := (y-a.1)/d
      have hd : 0<d := sub_pos.mpr hO.1
      have hd' : b.1-a.1≠0 := sub_ne_zero.mpr hO.1.ne'
      have hl : 0≤l := div_nonneg (sub_nonneg.mpr hyb) hd.le
      have hr : 0≤r := div_nonneg (sub_nonneg.mpr hy) hd.le
      have hsum : l+r=1 := by unfold l r d; field_simp [hd']; ring
      have hy' : l*a.1+r*b.1=y := by unfold l r d; field_simp [hd']; ring
      have h := hf.2 (hS a (by simp)) (hS b (by simp)) hl hr hsum
      simp only [smul_eq_mul,hy'] at h
      calc
        f y ≤ l*f a.1+r*f b.1 := h
        _ ≤ l*a.2+r*b.2 := add_le_add (mul_le_mul_of_nonneg_left (hF a (by simp)) hl)
          (mul_le_mul_of_nonneg_left (hF b (by simp)) hr)
        _ = nullChord a b y := by unfold nullChord l r d; field_simp [hd']; ring
    · rw [nullLinearGrid, ite_eq_right hyb]
      refine ih hO.2.2 (fun k hk=>hS k (List.mem_cons_of_mem _ hk))
        (fun k hk=>hF k (List.mem_cons_of_mem _ hk)) (le_of_not_ge hyb) ?_
      obtain ⟨z,hz,hyz⟩ := hReach
      rcases List.mem_cons.mp hz with he | ht
      · subst z
        exact (hyb (hyz.trans hO.1.le)).elim
      · exact ⟨z,ht,hyz⟩

/-- The actual Schur response is below the certified linear envelope as
soon as the proper knot inequalities are established. The endpoint
inequality at one follows directly from the selected inverse moment. -/
theorem nullSchurTwoResponse_le_envelope
    (hKnot : ∀ k∈firstSchurKnot::schurKnots, k.1<1 →
      nullSchurTwoResponse (1-(k.1:ℝ))≤(k.2:ℝ))
    {y : ℝ} (hy : y∈Icc (0:ℝ) 1) :
    nullSchurTwoResponse (1-y)≤nullSchurTwoEnvelope y := by
  have hO : nullGridOrdered firstSchurKnot schurKnots := by decide +kernel
  have hK : ∀ k∈firstSchurKnot::schurKnots, k.1∈Icc (0:ℚ) 1 ∧ (k.1=1 → k.2=5) := by
    decide +kernel
  have hEnd : (1,5)∈schurKnots := by decide +kernel
  unfold nullSchurTwoEnvelope
  refine convex_grid_bound nullSchurTwoResponse_convex (nullGridOrdered_cast hO) ?_ ?_ ?_ ?_
  · intro k hk
    change k∈(firstSchurKnot::schurKnots).map castNullKnot at hk
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    have h := (hK q hq).1
    change (q.1:ℝ)∈Icc (0:ℝ) 1
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · intro k hk
    change k∈(firstSchurKnot::schurKnots).map castNullKnot at hk
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    change nullSchurTwoResponse (1-(q.1:ℝ))≤(q.2:ℝ)
    by_cases h : q.1=1
    · rw [h,(hK q hq).2 h,Rat.cast_one,sub_self]
      have h₅ := nullSchurTwoResponse_le (q:=0) (by norm_num)
      simpa only [Rat.cast_ofNat] using h₅
    · exact hKnot q hq (lt_of_le_of_ne (hK q hq).1.2 h)
  · simpa only [castNullKnot,firstSchurKnot,Rat.cast_zero] using hy.1
  · refine ⟨castNullKnot (1,5),List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨(1,5),hEnd,rfl⟩),?_⟩
    simpa only [castNullKnot,Rat.cast_one] using hy.2

/-- The actual order-two scalar test follows from the proper node
inequalities on the selected two-arm prior. -/
theorem nullSchurTwoResponse_scalar
    (hKnot : ∀ k∈firstSchurKnot::schurKnots, k.1<1 →
      nullSchurTwoResponse (1-(k.1:ℝ))≤(k.2:ℝ)) (cells : GridChecks)
    {p : ℝ} (hp : p∈Icc (0:ℝ) 1) :
    nullSchurTwoCostOf (fun y=>nullSchurTwoResponse (1-y)) p≤nullSchurTwoP p :=
  (nullSchurTwoCostOf_le (fun _ hy => nullSchurTwoResponse_le_envelope hKnot hy) hp).trans
    (nullSchurTwo_scalar cells hp)


def active : List ℕ := [0, 2, 3, 5, 6, 8, 11, 13, 15, 16, 18, 20, 22, 25, 29, 37, 46]

def row (i : ℕ) : SchurNullNodeRow := nullSchurNodeRows2.getD i ⟨0,0,[]⟩

def Checks : Prop :=
  ∀ i ∈ active, ∃ d n m, NullSchurNodeCheck d n m (row i) false

private def knot (i : ℕ) : ℚ×ℚ :=
  (((row i).yUnits:ℚ)/10^6,((row i).boundUnits:ℚ)/10^7)

private theorem knots_match : active.map knot ++ [(1,5)] = firstSchurKnot::schurKnots := by
  decide +kernel

private theorem valid (i : ℕ) (hi : i ∈ active) :
    i < nullSchurNodeRows2.length ∧ (row i).yUnits < 10^6 := by
  exact (show ∀ j ∈ active, j < nullSchurNodeRows2.length ∧ (row j).yUnits < 10^6
    by decide +kernel) i hi

private theorem knot_prices (h : Checks) :
    ∀ k∈firstSchurKnot::schurKnots, k.1<1 → nullSchurTwoResponse (1-(k.1:ℝ))≤(k.2:ℝ) := by
  intro k hk hK
  rw [← knots_match] at hk
  rcases List.mem_append.mp hk with hleft | hright
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hleft
    obtain ⟨index,units⟩ := valid i hi
    obtain ⟨d,n,m,c⟩ := h i hi
    have hr : row i ∈ nullSchurNodeRows2 := by
      unfold row
      rw [List.getD_eq_getElem _ _ index]
      exact List.getElem_mem index
    have bound : ((row i).yUnits:ℝ) ≤ 10^6 := by exact_mod_cast units.le
    have hq : (row i).q ∈ Icc (0:ℝ) 1 := by
      unfold SchurNullNodeRow.q
      exact ⟨sub_nonneg.mpr ((div_le_one (by norm_num)).mpr bound),
        sub_le_self _ (by positivity)⟩
    have out := nullSchurNode_response_of_chart (row i) false (Or.inl hr) hq (c.chart units)
    change nullSchurTwoResponse (row i).q ≤ _ at out
    simpa only [knot, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast,
      Rat.cast_intCast, SchurNullNodeRow.q] using out
  · have h' := List.mem_singleton.mp hright
    subst k
    norm_num at hK

/-- The existing operator input, proved with a smaller real-response envelope. -/
theorem test_of_checks (cells : GridChecks) (h : Checks) : Middle.Test₂ := by
  intro p hp
  change nullSchurTwoCostOf (fun y => nullSchurTwoResponse (1-y)) p ≤ nullSchurTwoP p
  exact nullSchurTwoResponse_scalar (knot_prices h) cells hp

#print axioms test_of_checks
end Response.SATSign.DotSparse2
