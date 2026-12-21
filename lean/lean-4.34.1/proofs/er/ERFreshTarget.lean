module

public import ERFullCharge
public import ERInsertLog
@[expose] public section

/-! A short test on the enlarged, publicly pinned graph. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l i n m t : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A}

open Response.Observation

variable [Nonempty A] [Nonempty (Slots (n*B l))]

def publicRead (F : FullLog l A n t → ℝ) (x : Input l A k n) (g : Graph (Slots (n*B l))) :=
  avg (pinDraw (labels x) t) (fun u => F (((fun j => (x j).1),some u),g))

theorem public_short {c : ℝ} {F : FullLog l A n t → ℝ} (hf : IsShort fullCode c F)
    (x : Input l A k n) : ShortGraph c (publicRead F x) := by
  intro g h
  have cmp := Probe.mono (pinDraw (labels x) t)
    (fun u => graph_short hf (fun j => (x j).1) (some u) g h)
  rw [Probe.add,avg_const] at cmp
  exact cmp

theorem short_mono {S : Type} [Fintype S] {c C : ℝ} (le : c ≤ C)
    {G : Graph S → ℝ} (hg : ShortGraph c G) : ShortGraph C G := by
  intro g h
  refine (hg g h).trans (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
  unfold Observation.charge
  split <;> first | exact le | exact le_rfl

variable [Nonempty (Slots ((n+1)*B l))]

def pinFee (l n t : ℕ) (c : ℝ) :=
  t*((↑(2*B l:ℕ):ℝ)*(2*c)/Fintype.card (Slots ((n+1)*B l)))

theorem moved_questions {c : ℝ} (hc : 0 ≤ c) {F : FullLog l A (n+1) t → ℝ}
    (hf : IsShort fullCode c F) (x : Input l A k (n+1)) (j : Fin (n+1))
    (g : Graph (Slots ((n+1)*B l))) :
    avg (pinDraw (labels (Slate.take j x)) t) (fun u =>
      F (((fun a => (x a).1),some (pinMove (insertAt l j) ∘ u)),g)) ≤
      publicRead F x g + pinFee l n t c := by
  have cmp := pin_transport (insertAt l j) (labels (Slate.take j x)) (labels x)
    (fun s => insert_label x j (.inl s)) (by positivity : 0 ≤ 2*c)
    (fun u => F (((fun a => (x a).1),some u),g)) (pins_short hc hf _ g)
  rw [Fintype.card_fin] at cmp
  exact cmp

#print axioms moved_questions
end Response.ERLower.Macro
