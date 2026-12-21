module

public import ERReverseLive
@[expose] public section

/-! Average over physical excess degrees and the omitted socket.
This single incidence operator also prices the forward anchor. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

def sockets (l : ℕ) : Probe.Law (FactoryPort l) :=
  ⟨socketWeight hd,socketWeight_nonneg hd,socketWeight_total hd⟩

theorem sockets_by_type (f : FactoryPort l → ℝ) :
    avg (sockets hd l) f =
      avg (tag hd l) (fun j => (∑ i, f ⟨j,i⟩) / ((j.val:ℝ)+1)) := by
  rw [avg,Fintype.sum_sigma,avg]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div,mul_sum]
  exact sum_congr rfl fun i _ => by simp only [sockets,socketWeight]; ring

theorem sockets_const (f : Z l → ℝ) :
    avg (sockets hd l) (fun t => f t.1) = avg (tag hd l) f := by
  rw [sockets_by_type]
  apply congrArg (avg _)
  funext j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [mul_div_cancel_left₀ _ (by positivity)]

abbrev Price (J : Type) (k l : ℕ) := (t : FactoryPort l) → PhysicalWord J k t.1.val → ℝ

def incident (a : Tag H.J k) (f : Price H.J k l) :=
  avg (sockets hd l) (fun t => starRead hk H.ν H.U (H.build t.1) t.2 a (f t))

theorem incident_mass (a : Tag H.J k) :
    incident hd hk H a (fun _ _ => 1) = supply hd (baseStars hk H) a := by
  rw [incident,sockets_by_type,supply,palm]
  apply congrArg (avg _)
  funext j
  simp only [starRead,baseStars,stars,div_eq_mul_inv,scale_right,avg_finset_sum']
  congr 1
  refine sum_congr rfl fun i _ => ?_
  apply congrArg (avg _)
  funext w
  by_cases e : (w i).tag = a <;> simp [e]

theorem incident_shift (a : Tag H.J k) (f : Price H.J k l) (b : ℝ) :
    incident hd hk H a (fun t w => f t w + b) =
      incident hd hk H a f + b * supply hd (baseStars hk H) a := by
  rw [← incident_mass]
  simp only [incident,starRead,← Probe.scale,← Probe.add]
  simp only [mul_ite,mul_one,mul_zero,ite_add_zero]

theorem incident_compare (hs : Stationary hk H.ν H.U hd H.build)
    {a b : Tag H.J k} {c δ : ℝ} (cost : Anchored hk H.ν H.U a b c δ)
    (f g W : Price H.J k l) (g₂ : ∀ t w, |g t w| ≤ 2)
    (step : ∀ t h w,
      f t (replaceParent (H.build t.1) t.2 a.2 h w) -
      g t (replaceParent (H.build t.1) t.2 b.2 h w) ≤
      W t (replaceParent (H.build t.1) t.2 a.2 h w)) :
    incident hd hk H a f - c * incident hd hk H b g ≤
      incident hd hk H a W + 2 * δ * (H.ν.w a.1.1 * deviation (H.U a.1.1)) := by
  have cmp := Probe.mono (sockets hd l) (fun t => star_compare hk H.ν H.U (H.build t.1)
    t.2 cost (f t) (g t) (W t) (g₂ t) (step t))
  have eq := sockets_const hd (fun j : Z l => raw H.ν H.U (inputBill hk H.U (H.build j) a.1.1))
  have paid := hs a.1.1 (fun s => |s.val - wild (H.U a.1.1)|) (by fun_prop)
  rw [SATGraph.avg_sub,Probe.scale,Probe.add,Probe.scale,eq] at cmp
  exact cmp.trans_eq (congrArg (fun x => incident hd hk H a W + 2*δ*x) paid)

#print axioms incident_compare
end Response.ERLower.WordKernel
