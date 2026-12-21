module

public import ERFreshShuffle
public import ERFreshTarget
@[expose] public section

/-! Move the hidden matching and pins to the enlarged socket set,
holding the entire enlarged word array fixed. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l i n m t : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A}

variable [Nonempty A] [Nonempty (Slots (n*B l))] [Nonempty (Slots ((n+1)*B l))]

theorem switch_role (hv : Function.Involutive rev) {c : ℝ} (hc : 0 ≤ c)
    {F : FullLog l A (n+1) t → ℝ} (hf : IsShort fullCode c F)
    (x : Input l A k (n+1)) (j : Fin (n+1)) (r : Fin m → A) :
    roleTest hv j F (Slate.take j x) (x j) r ≤
      orderRead hv (labels x) (Sum.elim r (starTags (x j).2)) (publicRead F x) +
        pinFee l n t c := by
  let a := fun i => (x i).1
  let v := Sum.elim r (starTags (x j).2)
  have he : Slate.expand j (x j).1 (fun i => (Slate.take j x i).1) = a :=
    Slate.restore j a
  let T := pinDraw (labels (Slate.take j x)) t
  let G := orderDraw hv (labels x) v
  let R := fun u g => F ((a,some (pinMove (insertAt l j) ∘ u)),g)
  have eq : roleTest hv j F (Slate.take j x) (x j) r = avg T (fun u => avg G (R u)) := by
    unfold roleTest
    apply congrArg (avg T)
    funext u
    simp only [place,he]
    exact (order_reindex (insertAt l j) (Equiv.refl _) (insert_label x j)
      (s:=v) (r:=v) (fun _ => rfl) hv (R u)).trans (order_mean hv _ _ _)
  rw [eq,Probe.swap T G R,order_mean]
  have cmp := Probe.mono G (moved_questions hc hf x j)
  rwa [Probe.add,avg_const] at cmp

#print axioms switch_role
end Response.ERLower.Macro
