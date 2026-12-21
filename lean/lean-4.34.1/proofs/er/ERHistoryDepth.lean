module

public import ERHistoryGrow
@[expose] public section

/-! Exact finite-depth bare histories. At depth zero the only history
is unit. Every positive depth stores the excess degree and an ordered
list of histories one level shorter. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k l : ℕ} {d : ℝ} (hk : 2 ≤ k) (hd : 0 < d)

structure History (l : ℕ) where
  J : Type
  finite : Fintype J
  ν : @Probe.Law J finite
  U : J → ER.Law
  build : Builder J l

attribute [instance] History.finite

def base (P : ER.Law) (l : ℕ) : History l where
  J := Unit
  finite := inferInstance
  ν := SATGraph.atom ()
  U _ := P
  build _ _ := ()

def deeper (H : History l) : History l where
  J := Layer H.J l
  finite := inferInstance
  ν := grow H.ν hd l
  U := messageLaw hk H.U
  build := extend H.build

def tree (P : ER.Law) (l : ℕ) : ℕ → History l
  | 0 => base P l
  | i+1 => deeper hk hd (tree P l i)

def Fixed (P : ER.Law) (l : ℕ) := ∀ f : UnitInterval → ℝ, Continuous f →
  avg (Macro.tag hd l) (fun j => ∫ u, f (message hk u) ∂ER.listLaw P j.val) =
    ∫ t, f t ∂P.toMeasure

def Exact (P : ER.Law) (H : History l) :=
  Mixture H.ν H.U P ∧ Stationary hk H.ν H.U hd H.build

theorem base_exact {P : ER.Law} (fixed : Fixed hk hd P l) : Exact hk hd P (base P l) := by
  have mix : Mixture (SATGraph.atom ()) (fun _ => P) P := by
    intro f _
    simp
  refine ⟨mix,?_⟩
  intro i f cf
  obtain ⟨⟩ := i
  have one : (SATGraph.atom ()).w () = 1 := by simp [SATGraph.atom]
  simp only [base,one,↓reduceIte,one_mul]
  refine Eq.trans ?_ (fixed f cf)
  apply congrArg (avg (Macro.tag hd l))
  funext j
  exact raw_project _ _ mix (fun u : Inputs j.val => f (message hk u))
    (cf.comp (continuous_message hk _))

theorem deeper_exact {P : ER.Law} {H : History l} (ok : Exact hk hd P H) :
    Exact hk hd P (deeper hk hd H) :=
  ⟨grow_mixture hk H.ν H.U hd H.build ok.1 ok.2,
    grow_stationary hk H.ν H.U hd H.build ok.2⟩

theorem tree_exact {P : ER.Law} (fixed : Fixed hk hd P l) (i : ℕ) :
    Exact hk hd P (tree hk hd P l i) := by
  induction i with
  | zero => exact base_exact hk hd fixed
  | succ i ih => exact deeper_exact hk hd ih

#print axioms tree_exact
end Response.ERLower.WordKernel
