module

public import Response.SATGraph.Printing
@[expose] public section

/-!
# Cancelling the entire random base

After either experiment the visible record identifies the old graph
and public types. These need not have a prescribed law. In particular,
their entropy is *the same random-base entropy* in both comparisons,
not the entropy of a typical hidden word.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {X Y Z V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]

theorem mix_support {q : Probe.Law X} {K : X → Probe.Law Y} {y : Y}
    (h : 0 < (mix q K).w y) : ∃ x, 0 < q.w x ∧ 0 < (K x).w y := by
  by_contra! hh
  change 0 < ∑ x, q.w x * (K x).w y at h
  apply h.not_ge
  apply sum_nonpos
  intro x _
  rcases (q.nonneg x).eq_or_lt with he|hp
  · simp [← he]
  exact mul_nonpos_of_nonneg_of_nonpos hp.le (hh _ hp)

theorem push_support {q : Probe.Law X} {f : X → Y} {y : Y}
    (h : 0 < (push q f).w y) : ∃ x, 0 < q.w x ∧ f x = y := by
  obtain ⟨x,hx,hy⟩ := mix_support h
  refine ⟨x,hx,?_⟩
  by_contra he
  simp [atom,he] at hy

/-- A publicly labelled mixture. The label alone need not identify
the input: the output may be essential to decode it. -/
def announce (q : Probe.Law X) (lab : X → V) (K : X → Probe.Law Y) :=
  push (joint q K) (fun s => (lab s.1,s.2))

def Visible (lab : X → V) (K : X → Probe.Law Y) :=
  ∀ x x' y, lab x = lab x' → 0 < (K x).w y → 0 < (K x').w y → x = x'

theorem announced_entropy (q : Probe.Law X) {lab : X → V} {K : X → Probe.Law Y}
    (hv : Visible lab K) :
    Profile.entropy (announce q lab K) = Profile.entropy q +
      avg q (fun x => Profile.entropy (K x)) := by
  rw [← chain]
  apply entropy_push_eq
  rintro ⟨x,y⟩ ⟨x',y'⟩ h h' e
  obtain ⟨el,ey⟩ := Prod.mk.inj e
  change y = y' at ey
  subst y'
  have hx : 0 < (K x).w y := pos_of_mul_pos_right h (q.nonneg x)
  have hx' : 0 < (K x').w y := pos_of_mul_pos_right h' (q.nonneg x')
  exact Prod.ext (hv x x' y el hx hx') rfl

omit [Fintype X] [Fintype V] in
theorem visible_of_readout {G : Type} {lab : X → V} {K : X → Probe.Law Y}
    (graph : X → G) (read : Y → G)
    (hid : ∀ x x', lab x = lab x' → graph x = graph x' → x = x')
    (hr : ∀ x y, 0 < (K x).w y → read y = graph x) :
    Visible lab K :=
  fun x x' y e h h' => hid x x' e ((hr x y h).symm.trans (hr x' y h'))

theorem public_fibre_bound {T : ℕ} {c : ℝ} (q : Probe.Law X) (lab : X → V)
    {Y Z : ℕ → Type} [∀ t, Fintype (Y t)] [∀ t, Fintype (Z t)]
    (B : ∀ t, X → Probe.Law (Y t)) (R : ∀ t, X → Probe.Law (Z t))
    (hb : ∀ t, Visible lab (B t)) (hr : ∀ t, Visible lab (R t))
    (cost : X → ℝ)
    (hf : ∀ x, c * (∑ t ∈ range T,
       (Profile.entropy (R t x) - Profile.entropy (B t x))) ≤ cost x) :
    c * (∑ t ∈ range T, (Profile.entropy (announce q lab (R t)) -
      Profile.entropy (announce q lab (B t)))) ≤ avg q cost := by
  simp only [announced_entropy q (hb _),announced_entropy q (hr _),
    add_sub_add_left_eq_sub,← SATGraph.avg_sub,← Probe.avg_sum,← Probe.scale]
  exact Probe.mono q hf

namespace Printing

variable {S A I W U : Type} [Fintype W] [Fintype U] [Fintype I] [Nonempty I] [Fintype S]
  {T : Tables A I S} {rev : A → A} {k : ℕ}
  (B : Printing T rev U X k) (w : W → S → A) (P : ∀ z, Pairing rev (w z))
  [∀ z u, Nonempty (Pairing.Attachment (P z) (B.word u))]

omit [Fintype I] [Nonempty I] in
theorem recover (q : Probe.Law W) (K : W → Probe.Law Y) (G : Graph S)
    (read : X → Graph S) (h : ∀ z u (d : Pairing.Attachment (P z) (B.word u)),
      read (B.emit d.old) = G)
    (x : Y × X) (hx : 0 < (mix q (wire K (fun z _ => B.printLaw w P z))).w x) :
    read x.2 = G := by
  obtain ⟨z,_,hz⟩ := mix_support hx
  have he : 0 < (B.printLaw w P z).w x.2 := pos_of_mul_pos_right hz ((K z).nonneg x.1)
  obtain ⟨u,_,hu⟩ := mix_support he
  obtain ⟨d,_,hd⟩ := push_support hu
  rw [← hd]
  exact h z u d

end Printing

end Response.SATGraph
