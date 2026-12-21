module

public import SATEnergyFiniteGardenTable
public import Response.ER.Transversal
@[expose] public section

/-!
Draw a fresh, independent permutation *for each owner*, and use just
that owner's image. In particular this is sampling with replacement;
there is no balancing condition on a realized hidden word. The public
owner degrees and sign words are deterministic, but the clause sign
word is hidden. An auxiliary common-permutation coupling verifies
the mean histogram; it is NOT the sampler.
-/

noncomputable section
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.CensusReturn
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open EnergyBridge
section Redraw
variable {I A O S : Type} [Fintype I] [Fintype O] [Fintype S] [DecidableEq O]

theorem independentAt (μ : Probe.Law S) (o : O) (f : S → ℝ) :
    avg (iid μ O) (fun x => f (x o)) = avg μ f := by
  rw [refresh μ o]
  simp only [Function.update_self,avg_const]

theorem redraw_total (μ : Probe.Law S) (owner : I → O)
    (perm : S → Equiv.Perm I) (f : I → ℝ) :
    avg (iid μ O) (fun x => ∑ i, f (perm (x (owner i)) i)) = ∑ i, f i := by
  rw [Probe.avg_sum]
  have he (i : I) : avg (iid μ O) (fun x => f (perm (x (owner i)) i)) =
      avg μ (fun s => f (perm s i)) := independentAt μ (owner i) (fun s => f (perm s i))
  simp only [he]
  rw [← Probe.avg_sum μ univ (fun s i => f (perm s i))]
  simp only [Equiv.sum_comp,avg_const]

theorem redraw_pile (μ : Probe.Law S) (owner : I → O)
    (perm : S → Equiv.Perm I) (c : I → A) (a : A) :
    avg (iid μ O) (fun x => (pile (fun i => c (perm (x (owner i)) i)) a : ℝ)) =
    (pile c a : ℝ) := by
  simp only [pile_eq,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact redraw_total μ owner perm (fun i => if c i = a then 1 else 0)

end Redraw

variable {Y V : Type} [Fintype Y] [Fintype V] {u : ℕ} [NeZero u]
    (degree : V → ℕ) (l : Response.SATGraph.Ports u → Bool × Y)
    (r : OrderedVariablePorts degree → Bool × Y)
    (h : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a})

def signType (v : V) : Σ n : ℕ, Fin n → Bool :=
  ⟨degree v,fun i => (r ⟨v,i⟩).1⟩

abbrev RPerm := {e : Equiv.Perm V // ∀ v, signType degree r (e v) = signType degree r v}

instance rperm_inhabited : Nonempty (RPerm degree r) :=
  ⟨⟨Equiv.refl _,fun _ => rfl⟩⟩

abbrev Seed (u : ℕ) := Equiv.Perm (Fin u) × RPerm degree r
abbrev Owners (u : ℕ) (V : Type) := Fin u ⊕ V
abbrev RedrawState (u : ℕ) := Owners u V → Seed degree r u

def leftPerm (z : Seed degree r u) : Equiv.Perm (Fin (u*3)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr z.1 (Equiv.refl (Fin 3))).trans finProdFinEquiv)

def variablePerm (z : RPerm degree r) : Equiv.Perm (OrderedVariablePorts degree) :=
  Equiv.sigmaCongr z.1 (fun v => finCongr (congrArg Sigma.fst (z.2 v)).symm)

def rightIndex : Fin (u*3) ≃ OrderedVariablePorts degree :=
  finProdFinEquiv.symm.trans (balancedSocketEquiv l r h)

def rightPerm (z : Seed degree r u) : Equiv.Perm (Fin (u*3)) :=
  (rightIndex degree l r h).trans
    ((variablePerm degree r z.2).trans (rightIndex degree l r h).symm)

def leftOwner (u : ℕ) (V : Type) (i : Fin (u*3)) : Owners u V :=
  Sum.inl (finProdFinEquiv.symm i).1

def rightOwner (i : Fin (u*3)) : Owners u V :=
  Sum.inr ((rightIndex degree l r h) i).1

abbrev baseColour := l ∘ (finProdFinEquiv : Response.SATGraph.Ports u ≃ Fin (u*3)).symm
abbrev live := liveMacroColour (baseColour l)

section
variable {A : Type} [Fintype A] {b : ℕ} [NeZero b] (c : Fin b → A)
theorem liveWeight (f : Fin b → A) (hp : Function.Surjective f) (a : A) :
    0 < (push (Probe.uniform (Fin b)) f).w a ∧
    (pile f a:ℝ) = b * (push (Probe.uniform (Fin b)) f).w a := by
  have he : (push (Probe.uniform (Fin b)) f).w a = (pile f a : ℝ) / b := by
    let g : A → ℝ := fun y => if y=a then 1 else 0
    have hm (q : Probe.Law A) : q.w a = avg q g := by simp [avg,g,mul_ite]
    rw [hm,avg_push,uniform_indicator_mass,Fintype.card_fin,pile,Fintype.card_subtype]
  rw [he]
  have hn : 0 < pile f a := Fintype.card_pos_iff.mpr (by obtain ⟨x,hx⟩ := hp a; exact ⟨x,hx⟩)
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  exact ⟨div_pos (Nat.cast_pos.mpr hn) hb,(mul_div_cancel₀ _ hb.ne').symm⟩

omit [Fintype A] [NeZero b] in
theorem live_surj (c : Fin b → A) : Function.Surjective (liveMacroColour c) := by
  intro a
  obtain ⟨x,hx⟩ := a.property
  exact ⟨x,Subtype.ext hx⟩
end

def redrawGarden : Garden (LiveMacroColour (baseColour l)) (RedrawState degree r u) PUnit (u*3) where
  p := push (Probe.uniform (Fin (u*3))) (live l)
  hp a := (liveWeight (live l) (live_surj (baseColour l)) a).1
  q := iid (Probe.uniform (Seed degree r u)) (Owners u V)
  tag _ := PUnit.unit
  left x i := live l (leftPerm degree r (x (leftOwner u V i)) i)
  right x i := live l (rightPerm degree l r h (x (rightOwner degree l r h i)) i)
  ml a := by
    exact (redraw_pile (Probe.uniform (Seed degree r u)) (leftOwner u V) (leftPerm degree r) (live l) a).trans
      (liveWeight (live l) (live_surj (baseColour l)) a).2
  mr a := by
    exact (redraw_pile (Probe.uniform (Seed degree r u)) (rightOwner degree l r h) (rightPerm degree l r h) (live l) a).trans
      (liveWeight (live l) (live_surj (baseColour l)) a).2

#print axioms redraw_total
#print axioms redrawGarden
end Response.SATModel.CensusReturn
