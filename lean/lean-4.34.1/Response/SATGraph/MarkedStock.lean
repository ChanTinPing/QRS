module

public import Response.SATGraph.Unpin
public import Response.SATGraph.Pivot
@[expose] public section

/-!
# The deletion comparison in physical coordinates

No random order, colour or indicator of an internal edge is given to the
observer. The nominated port *is* public, in both experiments.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

open Fintype Sum Response.ERLower

variable {S T A J : Type} [Fintype A] [Fintype S] [Fintype T] [Fintype J]
    {rev : A → A} {w : S → A} {z : T → A} {k m : A → ℕ}

namespace Graph

def place (e : S ≃ T) (G : Graph S) : Graph T := fun x y => G (e.symm x) (e.symm y)

def hole (G : Graph S) (x : S) : Prop := ∀ y, ¬ G x y

def pin (G : Graph S) : Graph (S ⊕ Unit)
  | inl x, inl y => G x y
  | _,_ => False

omit [Fintype S] [Fintype T] in
theorem place_hole (e : S ≃ T) (G : Graph S) (x : S) :
    hole (place e G) (e x) ↔ hole G x := by
  simp only [hole,place,e.symm_apply_apply]
  exact (e.symm.surjective.forall (p:=fun y => ¬ G x y)).symm

end Graph

namespace Pairing

def fee (rev : A → A) (w : S → A) (k : A → ℕ) (F : Pairing rev w → ℝ) :=
  if _h : Nonempty (Pool rev w k) then avg (uniform (Pool rev w k)) (fun P => F P.val) else 0

theorem fee_eq (F : Pairing rev w → ℝ) [Nonempty (Pool rev w k)] :
    fee rev w k F = avg (uniform (Pool rev w k)) (fun P => F P.val) := by
  unfold fee
  split; rfl; contradiction

theorem fee_abs {F : Pairing rev w → ℝ} (h : ∀ P, |F P| ≤ 1) :
    |fee rev w k F| ≤ 1 := by
  unfold fee
  split
  · exact abs_avg_bound _ fun _ => h _
  simp

omit [Fintype A] in
theorem growing_abs {g : J → A} (P : Pairing rev w)
    {F : Graph (S ⊕ J) → ℝ} (h : ∀ G, |F G| ≤ 1) :
    |P.growing g F| ≤ 1 := by
  unfold growing
  split
  · exact abs_avg_bound _ fun _ => h _
  simp

theorem nominated (e : S ≃ T) (he : ∀ x, z (e x) = w x) (x : S)
    [Nonempty (Pool rev w k)] [Nonempty (Pool rev z k)] (F : Graph T → ℝ) :
    fee rev z k (fun P => if P.Hole (e x) then F P.adj else 0) =
      fee rev w k (fun P => if P.Hole x then F (Graph.place e P.adj) else 0) := by
  let E := movePool (rev:=rev) e he k
  rw [fee_eq,fee_eq]
  symm
  unfold avg
  refine Fintype.sum_equiv E _ _ fun P => ?_
  simp only [uniform,card_congr E]
  change _ = _ * (if Graph.hole (Graph.place e P.val.adj) (e x) then
      F (Graph.place e P.val.adj) else 0)
  rw [Graph.place_hole]
  rfl

omit [Fintype S] [Fintype A] in
theorem pin_adj (P : Pairing rev w) (g : Unit → A) :
    Graph.pin P.adj = (appendHoles P g).adj := by
  funext x y; cases x <;> cases y <;> rfl

theorem priced_deletion (hr : Function.Involutive rev)
    (v : J → A) (a : A) (e : ((S ⊕ J) ⊕ Unit) ≃ T)
    (he : ∀ x, z (e x) = Sum.elim (Sum.elim w v) (fun _ : Unit => a) x)
    (hk : m = fun a => demand rev v a + k a)
    [Nonempty (Pool rev w m)]
    {r : ℝ} (h₁ : ∀ j, (k (v j):ℝ) + card J ≤
      Fintype.card {y // Sum.elim w v y = v j} * r)
    (γ : ℝ) {η : ℝ} (hγ : |γ * ((pinnedStock k (fun _ : Unit => a) a:ℝ) /
      Fintype.card {x // z x = a}) - 1| ≤ η)
    (F : Graph T → ℝ) (hf : ∀ G, |F G| ≤ 1) :
    |γ * fee rev z (pinnedStock k (fun _ : Unit => a)) (fun P =>
        if P.Hole (e (inr ())) then F P.adj else 0) -
      fee rev w m (fun P => P.growing v (fun G => F (Graph.place e (Graph.pin G))))| ≤
      η + 2*(card J * r) := by
  subst m
  let h := fun _ : Unit => a
  let W := Sum.elim (Sum.elim w v) h
  let : Nonempty (Pool rev (Sum.elim w v) k) := by
    let P : Pool rev w (fun a => demand rev v a + k a) := Classical.choice inferInstance
    let Q := poolEquiv hr w v k ⟨P,Classical.choice inferInstance⟩
    exact ⟨Q.val,Q.property.2⟩
  let : Nonempty (Pool rev W (pinnedStock k h)) := by
    let P : Pool rev (Sum.elim w v) k := Classical.choice inferInstance
    exact ⟨appendHoles P.val h,by rw [appendedStock,P.property]⟩
  let : Nonempty (Pool rev z (pinnedStock k h)) :=
    ⟨movePool e he _ (Classical.choice inferInstance)⟩
  have hc : card {x // z x = a} = card {x // W x = a} := by
    symm
    exact Fintype.card_congr (Equiv.subtypeEquiv e (fun x => by rw [he]))
  rw [hc] at hγ
  rw [nominated e he,fee_eq,fee_eq]
  simp only [growing_eq,grow_eq _ hr,pin_adj _ (fun _ : Unit => a)]
  exact Fresh.cut_one hr a h₁ γ hγ (fun P => F (Graph.place e P.adj)) (fun _ => hf _)

end Pairing

end Response.SATGraph
