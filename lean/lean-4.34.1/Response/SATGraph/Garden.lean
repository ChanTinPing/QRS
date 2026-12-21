module

public import Response.SATGraph.Sites
public import Response.SATGraph.Addresses
public import Response.SATGraph.Payments
@[expose] public section

/-!
# Equal-size iid macro sampler

No integer requirement on the public mark law. Even the two sides of
one macro may be dependent: the two *mean* histograms must agree.
The entropy ledger below uses the very same observed law at the end
of one step and at the start of the next.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Slate

open Bipartite
variable {A X D Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {b n m H : ℕ}


structure Garden (A X D : Type) [Fintype A] [Fintype X] (b : ℕ) where
  p : Probe.Law A
  hp : ∀ a, 0 < p.w a
  q : Probe.Law X
  tag : X → D
  left : X → Fin b → A
  right : X → Fin b → A
  ml : ∀ a, avg q (fun x => (pile (left x) a:ℝ)) = b*p.w a
  mr : ∀ a, avg q (fun x => (pile (right x) a:ℝ)) = b*p.w a

abbrev Addr (Γ A : Type) (b : ℕ) := Γ × At b × (Bool × A)

def lookup (loc : Fin n ↪ Γ) : Ports n b × (Bool × A) ↪ Addr Γ A b where
  toFun z := (loc (ports n b z.1).1,(ports n b z.1).2,z.2)
  inj' := by
    intro u v e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    obtain ⟨e₃,e₄⟩ := Prod.mk.inj e₂
    exact Prod.ext ((ports n b).injective (Prod.ext (loc.injective e₁) e₃)) e₄

namespace Garden
variable (M : Garden A X D b)

def probe (s : At b × (Bool × A)) (x : X) : Prop :=
  (s.1.2, if s.1.2 then M.right x s.1.1 else M.left x s.1.1) = s.2

def extra := batch (layout b) M.left M.right M.q M.tag

def test (loc : Fin n ↪ Γ) := check loc M.probe

omit [Fintype D] in
theorem read_slot (loc : Fin n ↪ Γ) (z : Fin n → X) (s : Ports n b) (c : Bool × A) :
    M.test loc (lookup loc (s,c)) z = decide (col (book M.left z) (book M.right z) s = c) := by
  change check loc M.probe (loc (ports n b s).1,(ports n b s).2,c) z = _
  rw [check_here]
  exact decide_eq_decide.mpr (by cases s <;> rfl)

def good (n m : ℕ) (d : ℝ) (z : (Fin n → X) × (Fin m → A)) :=
  (Band M.p (n*b) d (pile (book M.left z.1)) ∧
   Band M.p (n*b) d (pile (book M.right z.1))) ∧ Band M.p m d (pile z.2)

omit [Fintype D] in
theorem bulk [NeZero b] (hn : 0 < n) (hm : 0 < m) {d : ℝ} (hd : 0 ≤ d) :
    bad (sample (iid M.q (Fin n)) M.p (Fin m)) (M.good n m d) ≤
      tripleRisk (Fintype.card A) n b m d := by
  let Q := sample (iid M.q (Fin n)) M.p (Fin m)
  have h₁ : push Q Prod.fst = iid M.q (Fin n) := cross_first _ _
  have h₂ : push Q Prod.snd = iid M.p (Fin m) := cross_second _ _
  have hi := triple_bad Q M.p M.q M.q Prod.fst h₁ Prod.fst h₁ Prod.snd h₂
    M.left M.right (by simp [NeZero.pos b])
    (by simpa only [Fintype.card_fin] using M.ml)
    (by simpa only [Fintype.card_fin] using M.mr) hd hn hm
  simp only [Fintype.card_fin] at hi
  exact hi

structure Safe (M : Garden A X D b) (n m H : ℕ) (d : ℝ) : Prop where
  dims : n*b = m+H
  positive : bad (sample (iid M.q (Fin n)) M.p (Fin m)) (M.good n m d) < 1
  gap : ∀ a, 2*d+(↑(b+b):ℝ) ≤ ((n*b:ℕ)- (m:ℝ))*M.p.w a

variable {M} {d : ℝ}

def stage (s : M.Safe n m H d) :
    Stage A (Fin n → X) (Fin n → D) (Slot n b) (Slot n b) m (b+b) H where
  q := iid M.q (Fin n)
  p := M.p
  left := book M.left
  right := book M.right
  showLabel v := M.tag ∘ v
  event := M.good n m d
  positive := s.positive
  room z hz := cap_band hz.1.1 hz.1.2 hz.2 s.gap
  sizeLeft := by simpa only [Slot,Fintype.card_prod,Fintype.card_fin] using s.dims
  sizeRight := by simpa only [Slot,Fintype.card_prod,Fintype.card_fin] using s.dims

variable (M) [Fintype Γ] [Nonempty Γ] [Nonempty A] [NeZero b]

def poolLaw (loc : Fin n ↪ Γ) (k t : ℕ) :=
  target (cross (iid M.q (Fin n)) (iid (uniform (Addr Γ A b)) (Fin t))) M.p k
    (fun w v => screen (book M.left w.1) (book M.right w.1)
      (Slate.visible loc M.probe M.tag w) v)

def value (loc : Fin n ↪ Γ) (k t : ℕ) := Profile.entropy (M.poolLaw loc k t)

end Garden
end Response.SATGraph.Slate
