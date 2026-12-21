module

public import Response.Regular.JointFactor
public import Response.Regular.Coupling
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

def transferPair (β : ℝ) (a u b : Labels C) :=
  transferLetter β a.1 u.1 b.1 * transferLetter β a.2 u.2 b.2

theorem paired_joint
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d) (hy : 0 < Y p (Fintype.card C) d)
    (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (i : Fin (d+1)) (a u b : Labels C) :
    fiber (fun x => wordPorts x i) (fun x => if centres x = a then pairedLaw p x else 0) (u,b) =
      pairPort p u * (tensor (q p (Fintype.card C)) p u b * pairPort p b) *
        transferPair (switchRate p (Fintype.card C) d) a u b := by
  let g := fun (l v r : Option C) (x : Fin (d+1) → Option C) =>
    if signal x = l ∧ portPair x i = (v,r) then (1:ℝ) else 0
  have e (l v r : Option C) :
      (∑ x : GoodWord C (d+1), starLaw p x.val * g l v r x.val) =
      headTable p d v r * transferLetter (switchRate p (Fintype.card C) d) l v r := by
    rw [good_sum p (g l v r),← joint_factor fp hz hy i]
    simp [g,signalJoint]
  have h := independent_moment p (fun x => g a.1 u.1 b.1 x.val) (fun y => g a.2 u.2 b.2 y.val)
  rw [e,e,port_factor fp hz hp hq,port_factor fp hz hp hq] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    have t : wordPorts x i = (u,b) ∧ centres x = a ↔
        (signal x.1.val = a.1 ∧ portPair x.1.val i = (u.1,b.1)) ∧
        (signal x.2.val = a.2 ∧ portPair x.2.val i = (u.2,b.2)) := by
      cases a; cases u; cases b
      simp only [wordPorts,doublePort,centres,portPair,Prod.mk.injEq]
      tauto
    simp only [g,← ite_and,t]
    split_ifs <;> first | ring1 | tauto
  · unfold pairPort tensor transferPair
    ring

end Response.Regular
