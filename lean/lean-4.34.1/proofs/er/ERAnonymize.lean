module

public import ERFreshShuffle
public import ERFullCharge
@[expose] public section

/-! Average over the unprinted insertion position and all fresh
degree data, then remove the buffered-prefix guard. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l i n m t : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A}

variable [Nonempty A] [Nonempty (Slots (n*B l))]
    {h : ℕ} {ρ : ℝ} (b : Buffer hd π rev n m h ρ)

def Buffer.newLog (t : ℕ) : Probe.Law (Insertion l A n t) :=
  b.trial.publicAdd starTags (portLayout l) (tag hd l) (tapes π) t

theorem Buffer.new_entropy (t : ℕ) :
    entropy (b.newLog t) = b.trial.addEntropy starTags (portLayout l) (tag hd l) (tapes π) t :=
  b.trial.public_entropy starTags (portLayout l) (tag hd l) (tapes π) t

def roles (hv : Function.Involutive rev) (hd : 0 < d) (π : Stars l A k)
    (m : ℕ) (F : FullLog l A (n+1) t → ℝ) :=
  avg (inventory hd π (n+1)) (fun x => avg (uniform (Fin (n+1))) (fun j =>
    avg (iid (marginal hd π) (Fin m)) (roleTest hv j F (Slate.take j x) (x j))))

theorem Buffer.unname {r₀ c : ℝ} (pos : 0 ≤ r₀) (fit : b.trial.Enough r₀) (hc : 0 ≤ c)
    {F : FullLog l A (n+1) t → ℝ} (hf : IsShort fullCode c F) :
    avg (unnamed (b.newLog t)) F ≤ roles b.invol hd π m F +
      exposure A l n m ρ * (Fintype.card (Digits l A (n+1) t)*c) +
        (↑(2*B l:ℕ):ℝ)*r₀*(↑(2*B l:ℕ)*(8*c)) := by
  let R (j : Fin (n+1)) := avg (inventory hd π (n+1)) (fun x =>
    avg (iid (marginal hd π) (Fin m)) (roleTest b.invol j F (Slate.take j x) (x j)))
  have cmp (j : Fin (n+1)) : avg (push (b.newLog t) (place j)) F ≤ R j +
      exposure A l n m ρ * (Fintype.card (Digits l A (n+1) t)*c) +
        (↑(2*B l:ℕ):ℝ)*r₀*(↑(2*B l:ℕ)*(8*c)) := by
    rw [avg_push]
    have left := b.trial.public_total starTags (portLayout l) (tag hd l) (tapes π)
      pos fit hc t (fun y => F (place j y))
      (fun a z u => move_short (insertAt l j) (graph_short hf (Slate.expand j a z)
        (some (pinMove (insertAt l j) ∘ u))))
      (fun x y => full_range hc hf (place j x) (place j y))
    rw [shuffle_role b j F] at left
    exact left.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (bands_bad hd π rev b.invol b.sym b.blocks b.requests b.radius) (by positivity))) le_rfl)
  have fair := Probe.mono (uniform (Fin (n+1))) cmp
  rw [Probe.add,Probe.add,avg_const,avg_const] at fair
  rw [unnamed,avg_mix,roles,Probe.swap (inventory hd π (n+1)) (uniform (Fin (n+1)))]
  exact fair

#print axioms Buffer.unname
end Response.ERLower.Macro
