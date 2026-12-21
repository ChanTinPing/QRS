module

public import Response.Regular.LowSample
public import Response.Regular.TwinKeep
@[expose] public section

open Real Finset Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype C] [LinearOrder C]
    {n : ℕ} {p t : ℝ} {g : FixedInput C n p}

def project (x : V → TwoWords C n) (f : TwoWords C n → GoodWord C (n+1)) :=
  fun i => (f (x i)).val

theorem projection (P : StarProfile V E g t) (x : V → TwoWords C n)
    (h : 0 < Fintype.card V) (f : TwoWords C n → GoodWord C (n+1))
    (ok : project x f ∈ typeSet V P.t) : approximate p t (sample x h) f := by
  intro i
  have hist : histogram (f ∘ x) i = histogram (project x f) i.val := by
    simp only [hist_sum,project,Function.comp_apply,Subtype.val_inj]
  have z : ((Fintype.card V:ℝ)) ≠ 0 := by positivity
  rw [sample_fiber,hist,(mem_filter.mp ok).2,P.typ,mul_div_cancel_left₀ _ z]
  exact P.rel i.val

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem aligned (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool)) (x : V → TwoWords C n)
    (a : pairedTape φ σ (project x Prod.fst)) (b : pairedTape φ σ (project x Prod.snd))
    (i : E) :
    (labels φ wordPorts x (σ (i,false))).swap = labels φ wordPorts x (σ (i,true)) := by
  have u := (tape_reverse _ _ _).mp a (φ (σ (i,false)))
  have v := (tape_reverse _ _ _).mp b (φ (σ (i,false)))
  rw [grouped_turn] at u v
  exact Prod.ext (Prod.ext (congrArg Prod.snd u).symm (congrArg Prod.snd v).symm)
    (Prod.ext (congrArg Prod.fst u).symm (congrArg Prod.fst v).symm)

end Response.Regular.Low
