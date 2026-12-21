module

public import Response.Cube.Stable
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B g j : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t c : ℝ}
    {s u : Station M X t B} {a : Chart X W n m} {R : Multiset (Bundle X)}
    {E : Ideal.Experiment X}

def spend (s : Station M X t B) (g : ℕ) := (g:ℝ) + s.K.card

def alarm (s : Station M X t B) (g : ℕ) :=
  B < g+3 ∨ (1 ≤ g ∧ M.base.card+B < s.K.card+3)

structure Travel (hd : 4 ≤ d) (hm : d-2 ≤ m) (a : Chart X W n m)
    (s u : Station M X t B) (g j : ℕ) : Prop extends s.After u where
  rows : g + W.card ≤ j
  keep : ∀ q, s.pending q → q.1 ∉ W → u.pending q
  bill : ∀ z ∈ u.ideal, a.Clean s z →
    spend u j ≤ spend s g + fuel hd hm (s.a.times z) (a.data z) t

structure Answer (a : Chart X W n m) (s u : Station M X t B) (b : Bool) : Prop where
  real : ∀ ω, u.real ω → (W ⊆ terminal (normalized ω) ↔ b = true)
  ideal : ∀ z ∈ u.ideal, mergeClear (a.data z) (s.a.times z) t ↔ b = true

def Limit (hd : 4 ≤ d) (hm : d-2 ≤ m) (a : Chart X W n m) (s : Station M X t B)
    (g : ℕ) (E : Ideal.Experiment X) (S : Sampling d) :=
  ∀ (u : Station M X t B) (j : ℕ) (r : ℝ), s.After u → j ≤ B → M.Ledger S t B j r →
    alarm u j → (∀ z ∈ u.ideal, a.Clean s z →
      spend u j ≤ spend s g + fuel hd hm (s.a.times z) (a.data z) t) → u.run E S r

def Return (hd : 4 ≤ d) (hm : d-2 ≤ m) (a : Chart X W n m) (s : Station M X t B)
    (g : ℕ) (E : Ideal.Experiment X) (S : Sampling d) (R : Multiset (Bundle X)) :=
  ∀ (u : Station M X t B) (j : ℕ) (r : ℝ), Travel hd hm a s u g j → j ≤ B →
    M.Ledger S t B j r → u.Stock R → ∀ b, Answer a s u b → u.run E S r

def Solve (hd : 4 ≤ d) (ht : 0 < t) (hu : t < 1)
    (E : Ideal.Experiment X) (M : Mode d) (B n : ℕ) :=
  ∀ {m : ℕ} {W : Finset (Edge d)} (hm : d-2 ≤ m), m ≤ d → 1 ≤ W.card → W.card ≤ 3 →
  ∀ {g : ℕ} {c : ℝ} {s : Station M X t B} {a : Chart X W n m} {R : Multiset (Bundle X)},
    B+1 ≤ n+g → g ≤ B → a.Fits s → s.Stock (a.resources + R) →
    M.Ledger (samplingAt d ht hu) t B g c →
    Limit hd hm a s g E (samplingAt d ht hu) →
    Return hd hm a s g E (samplingAt d ht hu) R →
    s.run E (samplingAt d ht hu) c

theorem Tape.movement {a : Chart X W (n+1) m} {A : Finset (Loc W m)}
    (h : Tape a s u A) (hd : 4 ≤ d) (hm : d-2 ≤ m) (upper : m ≤ d)
    (g : ℕ) : Travel hd hm a s u g (g+W.card) := by
  refine ⟨h.after,le_rfl,?_,?_⟩
  · intro q p off
    exact h.keep q p (fun i _ eq => off (eq ▸ (show (a.event i).1 ∈ W from i.1.property)))
  · intro z hz clean
    have le := (h.local z hz).trans (direct_bound hd hm upper clean.pos clean.reg)
    unfold spend
    rw [Nat.cast_add]
    linarith

end Response.Cube.Chart
