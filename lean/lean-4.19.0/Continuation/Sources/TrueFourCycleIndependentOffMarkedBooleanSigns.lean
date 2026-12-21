module

public import TrueFourCycleIndependentOffNativeMarkedCoefficient
@[expose] public section

namespace JSP960.TrueFourCycle

def offMarkMixed (f : Bool → Bool → ℝ) : ℝ :=
  f true true-f true false-f false true+f false false

/-- Common off-path failures multiply exactly once at a fork. -/
theorem off_mark_fork_exact (c : ℝ) (a b : Bool → ℝ) :
    offMarkMixed (fun i j => c*a i*b j) =
      c*(a true-a false)*(b true-b false) := by
  unfold offMarkMixed
  ring

/-- Propagate the combined response through one positive trunk
candidate; do not multiply two copies of its derivative. -/
theorem off_mark_common_ancestor_exact (c clock : ℝ) (Y : Bool → Bool → ℝ) :
    offMarkMixed (fun i j => c*(1-clock*Y i j)) =
      -(c*clock)*offMarkMixed Y := by
  unfold offMarkMixed
  ring

/-- For nested marks the first gate is forced off on the positive path. -/
theorem off_mark_nested_exact (c clock : ℝ) (Y : Bool → ℝ) :
    offMarkMixed (fun i j => c*(if i then 0 else (1-clock*Y j))) =
      c*clock*(Y true-Y false) := by
  change c*0-c*0-c*(1-clock*Y true)+c*(1-clock*Y false)=_
  ring

theorem off_mark_common_ancestor_scaled (c a clock : ℝ) (Y : Bool → Bool → ℝ) :
    offMarkMixed (fun i j => c*(1-a)*(1-clock*Y i j)) =
      -(c*(1-a)*clock)*offMarkMixed Y :=
  off_mark_common_ancestor_exact (c*(1-a)) clock Y

def offMarkedTrunk : List (ℝ × ℝ) → (Bool → Bool → ℝ) → Bool → Bool → ℝ
  | [], Y => Y
  | t::L, Y => fun i j=>t.1*(1-t.2*offMarkedTrunk L Y i j)

theorem off_mark_trunk_product (L : List (ℝ × ℝ)) (Y : Bool → Bool → ℝ) :
    offMarkMixed (offMarkedTrunk L Y) =
      (-1:ℝ)^L.length*(L.map (fun t=>t.1*t.2)).prod*offMarkMixed Y := by
  induction L with
  | nil => simp [offMarkedTrunk]
  | cons t L ih =>
    change offMarkMixed (fun i j=>t.1*(1-t.2*offMarkedTrunk L Y i j))=_
    rw [off_mark_common_ancestor_exact,ih]
    simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring

end JSP960.TrueFourCycle
