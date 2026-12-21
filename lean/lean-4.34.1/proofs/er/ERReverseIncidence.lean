module

public import ERReverseSocket
public import ERReverseTrim
@[expose] public section

/-! Discard the auxiliary entering symbol only after averaging
against its actual socket marginal. Ordered distinct socket pairs
can then be exchanged in the same word. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

def siteMean (f : Price H.J k l) :=
  avg (sockets hd l) (fun t => avg (baseStars hk H t.1)
    (fun w => f t (fun i => (w i).tag)))

theorem site_incident (f : Tag H.J k → Price H.J k l) :
    (∑ a, incident hd hk H a (f a)) =
    siteMean hd hk H (fun t w => f (w t.2) t w) := by
  simp only [incident,starRead,← avg_finset_sum',siteMean,baseStars,stars]
  apply congrArg (avg _)
  funext t
  apply congrArg (avg _)
  funext w
  simp

theorem site_marginal (f : Tag H.J k → ℝ) :
    siteMean hd hk H (fun t w => f (w t.2)) =
      ∑ a, supply hd (baseStars hk H) a * f a := by
  rw [← site_incident hd hk H (fun a _ _ => f a)]
  refine sum_congr rfl fun a _ => ?_
  rw [← incident_mass]
  simp only [incident,starRead,← scale_right,ite_mul,one_mul,zero_mul]

theorem site_symm (hs : Stationary hk H.ν H.U hd H.build) (f : Tag H.J k → ℝ) :
    siteMean hd hk H (fun t w => f (w t.2).swap) =
      ∑ a, supply hd (baseStars hk H) a * f a := by
  rw [site_marginal hd hk H (fun a => f a.swap)]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun a =>
    congrArg (· * f a.swap) (symmetric hk H.ν H.U hd H.build hs a).symm

theorem incident_gauge (G : Gauge H.J) (a : Tag H.J k) (f : H.J → Price H.J k l) :
    G.read a.2.1 (fun z => incident hd hk H a (f z)) ≤
      incident hd hk H a (fun t w => G.read a.2.1 (fun z => f z t w)) := by
  unfold incident starRead
  refine (G.average _ _ _).trans (Probe.mono _ fun t => ?_)
  refine (G.average _ _ _).trans (Probe.mono _ fun w => ?_)
  by_cases e : (w t.2).tag = a <;> simp only [e,↓reduceIte,G.zero,le_refl]

def pairFlip (n : ℕ) : (Σ i : Fin (n+1), OtherPorts i) ≃ (Σ i : Fin (n+1), OtherPorts i) where
  toFun p := ⟨p.2.val,p.1,Ne.symm p.2.property⟩
  invFun p := ⟨p.2.val,p.1,Ne.symm p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem flip_sum (f : Fin (n+1) → Fin (n+1) → ℝ) :
    (∑ i, ∑ j : OtherPorts i, f i j.val) = ∑ j, ∑ i : OtherPorts j, f i.val j := by
  rw [← Fintype.sum_sigma',← Fintype.sum_sigma']
  exact Fintype.sum_equiv (pairFlip n) _ _ fun _ => rfl

theorem other_sum (i : Fin (n+1)) (f : OtherPorts i → ℝ) :
    ∑ j, f j = ∑ j, f ⟨i.succAbove j,i.succAbove_ne j⟩ := by
  let e : Fin n ≃ OtherPorts i := Equiv.ofBijective
    (fun j => ⟨i.succAbove j,i.succAbove_ne j⟩) (by
      constructor
      · intro a b h
        exact Fin.succAbove_right_injective (congrArg Subtype.val h)
      intro a
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq a.property
      exact ⟨j,Subtype.ext hj⟩)
  exact (Equiv.sum_comp e f).symm

#print axioms site_symm
end Response.ERLower.WordKernel
