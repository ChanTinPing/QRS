module

public import Response.Cube.Costs
public import Response.Cube.Observed
@[expose] public section

noncomputable section
open Finset
namespace Response.Cube
variable {d : ℕ}

/-- Conditional activity mass, with a prescribed fallback on a null
history. Using p on a null common branch gives that branch zero fee. -/
def probability (S : Sampling d) (T A : Region d) (p : ℝ) :=
  if mass S T = 0 then p else loss S A T / mass S T

theorem probability_spec (S : Sampling d) (T A : Region d) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ probability S T A p ∧ probability S T A p ≤ 1 ∧
    loss S A T = mass S T * probability S T A p := by
  obtain ⟨x,hx,hx',eq⟩ := conditional_event S T A
  unfold probability
  rw [eq]
  split
  next e => simp [hp,hp',e]
  next e => simp [mul_div_cancel_left₀ _ e,hx,hx']

def admissible : QueryTree d → Prop
  | .answer _ => True
  | .cap _ y => 0 ≤ y ∧ y ≤ 1
  | .split _ p u v => 0 ≤ p ∧ p ≤ 1 ∧ admissible u ∧ admissible v
  | .bad _ _ p y v => 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ admissible v

/-- Cost of a single complete path. A discarded positive answer stops
immediately, so we dominate it by the cost along the negative continuation. -/
inductive Path (S : Sampling d) : Region d → QueryTree d → ℝ → Prop where
  | answer T b : Path S T (.answer b) 0
  | cap T A y : Path S T (.cap A y) 0
  | left {T A p u v r} (h : Path S (fun ω => T ω ∧ A ω) u r) :
      Path S T (.split A p u v) (|probability S T A p-p|+r)
  | right {T A p u v r} (h : Path S (fun ω => T ω ∧ ¬A ω) v r) :
      Path S T (.split A p u v) (|probability S T A p-p|+r)
  | discard {T A B p y v r} (h : Path S (fun ω => T ω ∧ ¬A ω) v r) :
      Path S T (.bad A B p y v) (probability S T A p+p+r)

variable {S : Sampling d} {T : Region d} {t : QueryTree d} {r : ℝ}

theorem budget_mono (h : Budget S T t r) {s : ℝ} (le : r ≤ s) : Budget S T t s := by
  induction h generalizing s with
  | answer T b r hr => exact .answer _ _ _ (hr.trans le)
  | cap T A y r hr hy hy' => exact .cap _ _ _ _ (hr.trans le) hy hy'
  | split a cost ha ha' hp hp' law pay _ _ l j =>
    exact .split a cost ha ha' hp hp' law pay (l (by linarith)) (j (by linarith))
  | bad a cost ha ha' hp hp' hy hy' law pay _ j =>
    exact .bad a cost ha ha' hp hp' hy hy' law pay (j (by linarith))

theorem worst_path (S : Sampling d) (T : Region d) (ht : admissible t) :
    ∃ r, Path S T t r ∧ Budget S T t r := by
  induction t generalizing T with
  | answer b => exact ⟨_,.answer _ _,.answer _ _ _ le_rfl⟩
  | cap A y => exact ⟨_,.cap _ _ _,.cap _ _ _ _ le_rfl ht.1 ht.2⟩
  | split A p yes no ih ik =>
    obtain ⟨hp,hp',hy,hn⟩ := ht
    obtain ⟨a,pa,ba⟩ := ih (fun ω => T ω ∧ A ω) hy
    obtain ⟨b,pb,bb⟩ := ik (fun ω => T ω ∧ ¬A ω) hn
    obtain ⟨h,h',law⟩ := probability_spec S T A p hp hp'
    by_cases ab : a ≤ b
    · refine ⟨_,.right pb,.split _ _ h h' hp hp' law le_rfl ?_ ?_⟩
      · exact budget_mono ba (by linarith)
      · exact budget_mono bb (by linarith)
    · refine ⟨_,.left pa,.split _ _ h h' hp hp' law le_rfl ?_ ?_⟩
      · exact budget_mono ba (by linarith)
      · exact budget_mono bb (by linarith)
  | bad A B p y no ih =>
    obtain ⟨hp,hp',hy,hy',hn⟩ := ht
    obtain ⟨b,pb,bb⟩ := ih (fun ω => T ω ∧ ¬A ω) hn
    obtain ⟨h,h',law⟩ := probability_spec S T A p hp hp'
    exact ⟨_,.discard pb,.bad _ _ h h' hp hp' hy hy' law le_rfl (budget_mono bb (by linarith))⟩

theorem budget_from_scans {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1)
    {o : Vertex d} {I : Finset (Fin d)} {i j : Fin d}
    (hi : i ∈ I) (hj : j ∈ I) {Q : Pairs d}
    (hQ : eligible I Q) (fresh : ({i,j} : Finset (Fin d)) ∉ Q)
    {K : Finset (Edge d)} {B H : ℕ}
    (ci : charge (charges o I K) i ≤ H) (cj : charge (charges o I K) j ≤ H)
    (valid : admissible t)
    (logs : ∀ r, Path (clockSampling d τ ht.le hu) T t r →
      ∃ n ≤ B, ∃ log : Fin n → Scan (clockSampling d τ ht.le hu) o I i j Q,
        (∀ k, ((log k).Z \ K).card ≤ B) ∧ r = ∑ k, (log k).realCost τ) :
    Budget (clockSampling d τ ht.le hu) T t (B * rowCost d I.card (2*H+B) τ) := by
  obtain ⟨r,p,w⟩ := worst_path (clockSampling d τ ht.le hu) T valid
  obtain ⟨n,cap,log,grow,eq⟩ := logs r p
  rw [eq] at w
  exact budget_mono w (trial_bound ht hu hi hj hQ fresh ci cj cap log grow)

end Response.Cube
