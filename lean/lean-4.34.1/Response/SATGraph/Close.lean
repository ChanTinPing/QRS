module

public import Response.SATGraph.Traverse
public import Response.SATGraph.Extract
public import Response.SATGraph.Occupancy
@[expose] public section

/-!
# Publicly disintegrated terminal KL cost

The kernel supplied to the formula lift uses ordinary labels, not a
visible graph in which the requests or the physical colours are marks.
It is defined also off the successful inventory event.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Slate

open Bipartite
variable {A X D Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {b n m H : ℕ}

open Real

namespace Garden

variable [Fintype Γ] [Nonempty Γ] [Nonempty A] [NeZero b] (M : Garden A X D b)
    {h k : ℕ} [Nonempty (OpenGraph (Slot n b) h)]

def publicLaw (n : ℕ) := iid (push M.q M.tag) (Fin n)

def graphLaw (n k h : ℕ) [Nonempty (OpenGraph (Slot n b) h)] :=
  readKernel (book M.left) (book M.right) (iid M.q (Fin n)) M.p
    (fun z => M.tag ∘ z) k h

def reject (n k : ℕ) :=
  bad (sample (iid M.q (Fin n)) M.p (Fin k)) (fit (book M.left) (book M.right))

def escape (Γ : Type) [Fintype Γ] (n k t : ℕ) (c : ℝ) :=
  log (Fintype.card (Window.Transcript (Addr Γ A b) t)) +
    penalty (Fintype.card (Bits D (Addr Γ A b) n t ⊕ pairSpace (Slot n b) (Slot n b)))
      c (M.reject n k)

omit [Fintype D] [Nonempty A] in
theorem reject_bound (hn : 0 < n) (hk : 0 < k) {d : ℝ} (hd : 0 ≤ d)
    (hg : ∀ a, 2*d ≤ ((↑(n*b:ℕ):ℝ)-k)*M.p.w a) :
    M.reject n k ≤ tripleRisk (Fintype.card A) n b k d := by
  refine le_trans ?_ (M.bulk hn hk hd)
  unfold reject
  rw [bad_avg,bad_avg]
  apply Probe.mono
  intro z
  by_cases hz : M.good n k d z
  · have hu : fit (book M.left) (book M.right) z := by
      intro a
      simpa using cap_band (j:=0) hz.1.1 hz.1.2 hz.2 (by simpa using hg) a
    simp [hu,hz]
  simp [hz]
  split <;> norm_num

theorem finish_one (loc : Fin n ↪ Γ) (t : ℕ) (hk : n*b = k+h) {c : ℝ} (hc : 0 ≤ c) :
    M.value loc k t ≤ Profile.entropy (joint (M.publicLaw n) (M.graphLaw n k h)) +
      M.escape Γ n k t c := by
  have hh := rescue (book M.left) (book M.right) (iid M.q (Fin n)) M.p
    (fun z => M.tag ∘ z) (iid (uniform (Addr Γ A b)) (Fin t))
    (fun z => replies (fun j => M.test loc j z.1) z.2) encode encode_inj
    (h:=h) (k:=k) (by simpa [Slot] using hk) hc
  rw [push_iid,add_assoc] at hh
  exact hh

theorem finish (loc : Fin n ↪ Γ) (T : ℕ) (hk : n*b = k+h) {c : ℝ} (hc : 0 ≤ c) :
    T * avg (M.publicLaw n) (fun x => flatCost (M.graphLaw n k h x)) ≤
      M.deficit loc T k h + ∑ t ∈ range T, M.escape Γ n k t c := by
  have hi : Fintype.card (Slot n b) = k+h := by simpa [Slot] using hk
  have sum := sum_le_sum (s:=range T) (fun t _ => M.finish_one loc t hk hc)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,chain] at sum
  have he : Profile.entropy (M.publicLaw n) = n*M.stamp := independent_stamp _ _
  rw [he] at sum
  simp only [flatCost,graph_entropy _ hi,avg_sub,avg_const,deficit,debt]
  linarith only [sum]


omit [Fintype Γ] [Nonempty Γ] in
theorem account [NeZero n] [NeZero (h+b)] {z : ℕ}
    {d δ c η ε K r : ℝ} (R : M.Road z n h d δ c η) (T : ℕ)
    (hh : h ≤ n*b) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hK : (↑(h+b:ℕ):ℝ)^(b+b) ≤ K)
    (hb : ∀ v : Fin (b+b) → Bool × A, normalizer (fun a => M.p.w a.2) v ≤ K)
    (hr : 0 < r) :
    4*ε^3 * (T * avg (M.publicLaw n)
      (fun x => flatCost (M.graphLaw n (n*b-h) h x))) ≤
      (∑ i ∈ Ico z n, toll R T ε K r i) + 4*ε^3 *
      (T * (logVolume (z*b-h) h + log (Fintype.card (Fin z → D))) +
        ∑ t ∈ range T, M.escape (Fin n) n (n*b-h) t c) := by
  have hu : 0 ≤ 4*ε^3 := by positivity
  have h₁ := M.start (locate R.lower) T (z*b-h) h
  have h₂ := traverse R T hε hK hb hr
  have h₃ := M.finish (h:=h) (k:=n*b-h) (locate (le_refl n)) T
    (Nat.sub_add_cancel hh).symm hc
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₃ hu]

end Garden
end Response.SATGraph.Slate
