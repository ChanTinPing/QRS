module

public import ERGraphCode
public import ERPinTransport
public import EROrderMove
@[expose] public section

/-! A common space for labelled graphs and their public pin records.
It contains both the transported old observation and the ordinary
enlarged output. The insertion index is absent. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

open Response.Observation

abbrev FullLog (l : ℕ) (A : Type) (n t : ℕ) :=
  ((Fin n → Z l) × Message l A n t) × Graph (Slots (n*B l))

variable {l n t : ℕ} {A : Type}

def fullCode (p : FullLog l A n t) : Digits l A n t → Bool
  | .inl (j,z) => decide (p.1.1 j = z)
  | .inr (.inl (x,y)) => decide (p.2 x y)
  | .inr (.inr none) => p.1.2.isSome
  | .inr (.inr (some (j,a))) => decide (p.1.2.map (fun v => v j) = some a)

theorem full_inj : Function.Injective (fullCode (l:=l) (A:=A) (n:=n) (t:=t)) := by
  rintro ⟨⟨z,o⟩,g⟩ ⟨⟨z',o'⟩,g'⟩ e
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext i
    simpa [fullCode] using congrFun e (.inl (i,z' i))
  · have eq := congrFun e (.inr (.inr none))
    cases o <;> cases o' <;> simp [fullCode] at eq ⊢
    rename_i f g
    funext j
    simpa [fullCode] using congrFun e (.inr (.inr (some (j,g j))))
  · funext x y
    apply propext
    simpa [fullCode] using congrFun e (.inr (.inl (x,y)))

variable [Fintype A] {c : ℝ} {F : FullLog l A n t → ℝ}

theorem graph_short (hf : IsShort fullCode c F) (z : Fin n → Z l) (o : Message l A n t) :
    ShortGraph c (fun g => F ((z,o),g)) := by
  intro g h
  refine (hf ((z,o),h) ((z,o),g)).trans (add_le_add le_rfl (le_of_eq ?_))
  unfold distance
  simp [Fintype.sum_sum_type,Fintype.sum_option,fullCode,Observation.charge]

theorem full_range (hc : 0 ≤ c) (hf : IsShort fullCode c F) (x y) :
    F x ≤ F y + Fintype.card (Digits l A n t)*c := by
  refine (hf y x).trans (add_le_add le_rfl ?_)
  unfold distance
  refine (sum_le_sum (g:=fun _ => c) (fun i _ => ?_)).trans_eq (by simp)
  unfold Observation.charge
  split <;> first | exact hc | exact le_rfl

end Response.ERLower.Macro
