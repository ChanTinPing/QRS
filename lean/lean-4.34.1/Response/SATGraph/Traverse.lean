module

public import Response.SATGraph.Advance
@[expose] public section

/-!
# The finite entropy telescope on one ambient array

The only analytic input of the telescope is the bound on its explicitly
specified price at each interior size. No additive continuity assumption on
a sequence of extensive entropies is needed.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Slate

open Bipartite
variable {A X D Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {b n m H : ℕ}

open Real

theorem independent_stamp (q : Probe.Law D) (n : ℕ) :
    Profile.entropy (iid q (Fin n)) = n*Profile.entropy q := by
  induction n with
  | zero => simp [entropy_own,iid]
  | succ n ih =>
    let e : D × (Fin n → D) ≃ (Fin (n+1) → D) := Fin.consEquiv (fun _ => D)
    have eq : iid q (Fin (n+1)) = push (joint q (fun _ => iid q (Fin n))) e := by
      apply law_ext
      intro G
      rw [iid_cons,avg_push,avg_joint]
      rfl
    rw [eq,entropy_relabel,chain,avg_const,ih]
    push_cast
    ring

namespace Garden

variable [Fintype Γ] [Nonempty Γ] [Nonempty A] [NeZero b] (M : Garden A X D b)

theorem start (loc : Fin n ↪ Γ) (T k h : ℕ) :
    M.deficit loc T k h ≤ T * (logVolume k h + log (Fintype.card (Fin n → D))) := by
  unfold deficit stamp
  rw [← independent_stamp (push M.q M.tag) n]
  exact opening (iid (push M.q M.tag) (Fin n)) (fun t => M.poolLaw loc k t)

variable {N z T h : ℕ} [NeZero N] {d δ c η ε K r : ℝ}

/-- At array size i the prefix has i b - (h+b) edges; the repaired
array has h holes, independently of i. -/
structure Road (M : Garden A X D b) (z N h : ℕ) (d δ c η : ℝ) : Prop where
  lower : z ≤ N
  safe : ∀ i, z ≤ i → i < N → M.Safe i (i*b-(h+b)) (h+b) d
  fee : ∀ i, z ≤ i → i < N → M.Budget i (i*b-(h+b)) d δ c η

variable {M} (R : M.Road z N h d δ c η)

def toll [NeZero (h+b)] (T : ℕ) (ε K r : ℝ) (i : ℕ) : ℝ :=
  if a : z ≤ i ∧ i < N then price (R.safe i a.1 a.2) (locate a.2.le)
    T h ε K r δ c η else 0

omit [Fintype Γ] [Nonempty Γ] in
theorem traverse [NeZero (h+b)] (T : ℕ)
    (hε : 0 ≤ ε) (hK : (↑(h+b:ℕ):ℝ)^(b+b) ≤ K)
    (hb : ∀ v : Fin (b+b) → Bool × A, normalizer (fun a => M.p.w a.2) v ≤ K)
    (hr : 0 < r) :
    4*ε^3 * (M.deficit (locate (le_refl N)) T (N*b-h) h -
      M.deficit (locate R.lower) T (z*b-h) h) ≤
        ∑ i ∈ Ico z N, toll R T ε K r i := by
  let U (i : ℕ) :=
    if hi : i ≤ N then M.deficit (locate hi) T (i*b-h) h else 0
  have one (i : ℕ) (hi : i ∈ Ico z N) :
      4*ε^3 * (U (i+1) - U i) ≤ toll R T ε K r i := by
    obtain ⟨hl,hr'⟩ := mem_Ico.mp hi
    have a := R.safe i hl hr'
    have inc := increment a (locate hr'.le) (locate hr') (locate_next _ _) T h
      (R.fee i hl hr') hε hK hb hr
    have ds := a.dims
    have h₁ : i*b-h = i*b-(h+b)+b := by omega
    have h₂ : (i+1)*b-h = i*b-(h+b)+b+b := by rw [Nat.succ_mul]; omega
    simp only [U,toll,dite_eq_left hr'.le,dite_eq_left (show i+1 ≤ N from hr'),
      dite_eq_left (show z ≤ i ∧ i < N from ⟨hl,hr'⟩),h₁,h₂]
    exact inc
  have hi := sum_le_sum one
  rw [← mul_sum,sum_Ico_sub U R.lower] at hi
  simpa only [U,dite_eq_left R.lower,dite_eq_left (le_refl N)] using hi


end Garden
end Response.SATGraph.Slate
