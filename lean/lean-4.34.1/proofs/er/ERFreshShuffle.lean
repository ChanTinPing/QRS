module

public import ERInsertLog
public import ERFreshPublic
@[expose] public section

/-! Move the independent public tag and its tape into a prescribed
position of the enlarged iid inventory. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l i n m t : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A}

theorem new_inventory (hd : 0 < d) (π : Stars l A k) (j : Fin (n+1)) (m : ℕ)
    (R : Input l A k n → (Z l × Tape l A k) → (Fin m → A) → ℝ) :
    avg (tag hd l) (fun a => avg (prefixLaw (inventory hd π n) (marginal hd π) m)
      (fun z => avg (tapes π a) (fun u => R z.1 (a,u) z.2))) =
    avg (inventory hd π (n+1)) (fun x => avg (iid (marginal hd π) (Fin m))
      (R (Slate.take j x) (x j))) := by
  let p := iid (marginal hd π) (Fin m)
  have he := Slate.fresh_iid (joint hd (tapes π)) j (fun z a => avg p (R z a))
  refine Eq.trans ?_ he.symm
  rw [Probe.swap,prefixLaw,avg_mix]
  apply congrArg (avg (inventory hd π n))
  funext z
  rw [avg_push]
  refine Eq.trans ?_ (Probe.swap (joint hd (tapes π)) p (R z)).symm
  apply congrArg (avg p)
  funext r
  simp only [avg,joint,disintegration,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

variable [Nonempty A] [Nonempty (Slots (n*B l))]

def roleTest (hv : Function.Involutive rev) (j : Fin (n+1))
    (F : FullLog l A (n+1) t → ℝ) (z : Input l A k n)
    (a : Z l × Tape l A k) (r : Fin m → A) :=
  avg (pinDraw (labels z) t) (fun o =>
    orderRead hv (Sum.elim (labels z) (starTags a.2)) (Sum.elim r (starTags a.2))
      (fun g => F (place j (a.1,(fun i => (z i).1),o,g))))

theorem shuffle_role {h : ℕ} {ρ : ℝ} (b : Buffer hd π rev n m h ρ)
    (j : Fin (n+1)) (F : FullLog l A (n+1) t → ℝ) :
    avg (tag hd l) (fun a => avg (prefixLaw b.trial.q b.trial.requests m)
      (b.trial.freshTest (tapes π a) starTags t (fun y => F (place j (a,y))))) =
    avg (inventory hd π (n+1)) (fun x => avg (iid (marginal hd π) (Fin m))
      (roleTest b.invol j F (Slate.take j x) (x j))) := by
  refine Eq.trans ?_ (new_inventory hd π j m (roleTest b.invol j F))
  apply congrArg (avg _)
  funext a
  apply congrArg (avg _)
  funext z
  rw [SingleStage.freshTest,SingleStage.readPins,pinDraw_eq,Probe.swap]
  rfl

#print axioms shuffle_role
end Response.ERLower.Macro
