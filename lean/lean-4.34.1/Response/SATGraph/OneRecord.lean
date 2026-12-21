module

public import Response.SATGraph.FinitePenalty
@[expose] public section

/-!
# A single weighted observation for both response and entropy

An unnormalised positive reading covers a sum over sizes, records,
and pin lengths. No independence among tests, limit distribution,
uniformity in the test, or uniqueness of a fixed point is required.
-/
open scoped Classical Topology
open Finset Filter
noncomputable section
namespace Response.SATGraph

/-- An expectation, possibly unnormalised. The readouts need not be
continuous or bounded outside the recorded set. -/
structure OneRecord {X : Type} (S : Set X) where
  read : (X → ℝ) → ℝ
  mono : ∀ f g, (∀ x ∈ S, f x ≤ g x) → read f ≤ read g
  add : ∀ f g, read (fun x => f x + g x) = read f + read g
  scale : ∀ (a : ℝ) f, read (fun x => a * f x) = a * read f

namespace OneRecord

variable {X I : Type} {S : Set X} (L : OneRecord S)

def mass := L.read (fun _ => 1)

theorem const (b : ℝ) : L.read (fun _ => b) = L.mass*b := by
  simpa only [mul_one,one_mul,mass,mul_comm b] using L.scale b (fun _ => 1)

theorem sub (f g : X → ℝ) :
    L.read (fun x => f x - g x) = L.read f - L.read g := by
  simp only [sub_eq_add_neg, L.add]
  have h := L.scale (-1) g
  simpa only [neg_one_mul] using congrArg (fun z => L.read f + z) h

theorem sum (u : Finset I) (f : I → X → ℝ) :
    L.read (fun x => ∑ i ∈ u, f i x) = ∑ i ∈ u, L.read (f i) := by
  induction u using Finset.induction_on with
  | empty => simp only [sum_empty,L.const,mul_zero]
  | @insert i u h ih =>
    simp only [sum_insert h]
    rw [L.add,ih]

/-- At any one test, compare a blank reading and a response reading
to exactly the same receipt. Only their upper and lower sides matter. -/
theorem subtract_blank (a b : X → ℝ) {z u v : ℝ}
    (blank : L.read (fun x => a x * (a x - b x)) - z ≤ u)
    (answer : z - L.read (fun x => b x * (a x - b x)) ≤ v) :
    L.read (fun x => (a x - b x)^2) ≤ u + v := by
  simp only [sq,sub_mul,L.sub]
  linarith only [blank,answer]

variable [TopologicalSpace X] {F : X → ℝ} {r : I → X → ℝ} {B : ℝ}

/-- One finite list of squared discrepancies pays for *every* record,
including ones generated using different physical sample sizes. -/
theorem invoice (hF : Continuous F) (hr : ∀ i, Continuous (r i))
    (hS : IsCompact S) (below : ∀ x ∈ S, (∀ i, r i x = 0) → F x < B) :
    ∃ (u : Finset I) (κ : ℝ), 0 ≤ κ ∧
      ∀ (Q : OneRecord S) (e : I → ℝ) (D δ : ℝ),
        (∀ i ∈ u, Q.read (fun x => (r i x)^2) ≤ e i) →
        D ≤ Q.read F + δ → D ≤ Q.mass * B + κ * ∑ i ∈ u, e i + δ := by
  obtain ⟨u,κ,hκ,h⟩ := finite_penalty hF hr hS below
  refine ⟨u,κ,hκ,?_⟩
  intro Q e D δ he hd
  have h1 := Q.mono F (fun x => B + κ * ∑ i ∈ u, (r i x)^2) h
  rw [Q.add,Q.const,Q.scale,Q.sum u (fun i x => (r i x)^2)] at h1
  exact hd.trans (add_le_add (h1.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_le_sum he) hκ))) le_rfl)


/-- In particular, the entropy reading is bounded if the local laws
are fixed in mean square. A different rate for each test is enough. -/
theorem eventual {J : Type} {l : Filter J} (Q : J → OneRecord S) (D δ : J → ℝ)
    (hF : Continuous F) (hr : ∀ i, Continuous (r i)) (hS : IsCompact S)
    (hB : 0 ≤ B) (below : ∀ x ∈ S, (∀ i, r i x = 0) → F x ≤ B)
    (hm : ∀ᶠ j in l, (Q j).mass ≤ 1)
    (ht : ∀ i, Tendsto (fun j => (Q j).read (fun x => (r i x)^2)) l (𝓝 0))
    (hd : Tendsto δ l (𝓝 0)) (pay : ∀ᶠ j in l, D j ≤ (Q j).read F + δ j)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ j in l, D j < B+ε := by
  obtain ⟨u,κ,_,h⟩ := invoice hF hr hS (B:=B+ε/2)
    (fun x hx hf => (below x hx hf).trans_lt (lt_add_of_pos_right _ (half_pos he)))
  have hz := (((tendsto_finsetSum (a:=fun _ => (0:ℝ)) u
    (fun i _ => ht i)).const_mul κ).add hd)
  simp only [sum_const_zero,mul_zero,add_zero] at hz
  filter_upwards [hm, pay,hz.eventually (gt_mem_nhds (half_pos he))] with j hj hpay hx
  have hb := h (Q j) (fun i => (Q j).read (fun x => (r i x)^2)) (D j) (δ j)
    (fun _ _ => le_rfl) hpay
  have hi := mul_le_mul_of_nonneg_right hj (add_nonneg hB (half_pos he).le)
  change κ * (∑ i ∈ u, (Q j).read fun x => (r i x)^2) + δ j < ε/2 at hx
  linarith only [hb,hi,hx]

end OneRecord

end Response.SATGraph
