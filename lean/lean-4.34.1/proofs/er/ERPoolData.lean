module

public import ERPoolLimit
public import Response.ERLower.ConditionalMix
@[expose] public section

/-! A real draw at a macro is a tape of incoming and outgoing
letters and port tags. The law below takes iid stars of its public
degree, then a separate request for the exposed edge symbols. -/
noncomputable section
namespace Response.ERLower.PortPool
open Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

structure Letter (A : Type) (k : ℕ) where
  incoming : Option (Fin k)
  outgoing : Option (Fin k)
  tag : A
  deriving Fintype

end Response.ERLower.PortPool

namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph PortPool
open scoped Classical Topology

abbrev Tape (l : ℕ) (A : Type) (k : ℕ) := Slots (B l) → PortPool.Letter A k

variable {d : ℝ} {k l i : ℕ} {A : Type} [Fintype A]

def starTape (j : Z l) (words : Fin (count j) → Fin (j.val+1) → PortPool.Letter A k) :
    Tape l A k := fun u => words (positions j u).1 (positions j u).2

def starDraw (j : Z l) (π : Probe.Law (Fin (j.val+1) → PortPool.Letter A k)) :
    Probe.Law (Tape l A k) :=
  push (tensor (fun _ : Fin (count j) => π)) (starTape j)

def tapeRead (t : I d l i → Tape l A k) (x : Slots (M d l i)) :=
  let u := (slots d l i).symm x
  t u.1 u.2

def tapeTag (t : I d l i → Tape l A k) (x : Slots (M d l i)) := (tapeRead t x).tag

def tapeSheet {R : Type}
    (shuffle : (Slots (M d l i) → A) → R → Probe.Law (Shuffle (M d l i)))
    (t : I d l i → Tape l A k) (r : R) : Sheet A (M d l i) k where
  g x := (tapeRead t x).incoming
  out x := (tapeRead t x).outgoing
  tag := tapeTag t
  law := shuffle (tapeTag t) r

def draws {R : Type} [Fintype R]
    (κ : Z l → Probe.Law (Tape l A k)) (req : Probe.Law R)
    (z : I d l i → Z l) : Probe.Law ((I d l i → Tape l A k) × R) :=
  disintegration (tensor (fun j => κ (z j))) (fun _ => req)

theorem draws_avg {R : Type} [Fintype R]
    (κ : Z l → Probe.Law (Tape l A k)) (req : Probe.Law R)
    (z : I d l i → Z l) (f : (I d l i → Tape l A k) × R → ℝ) :
    avg (draws κ req z) f = avg (tensor (fun j => κ (z j))) (fun t =>
      avg req (fun r => f (t,r))) := by
  rw [avg,Fintype.sum_prod_type]
  simp only [draws,disintegration,avg,mul_sum,mul_assoc]

def feasible {m : ℕ} (h : ℕ) (rev : A → A) (tag : Slots m → A)
    (q : Probe.Law (Shuffle m)) :=
  PortPool.Symmetric q tag ∧ Matched q tag rev h

variable {C : ℕ → Type} [∀ l, Fintype (C l)]
    (κ : ∀ l, Z l → Probe.Law (Tape l (C l) k))
    {R : ℕ → ℕ → Type} [∀ l i, Fintype (R l i)] (req : ∀ l i, Probe.Law (R l i))
    (shuffle : ∀ l i, (Slots (M d l i) → C l) → R l i → Probe.Law (Shuffle (M d l i)))

def markedLaw (l i : ℕ) (z : I d l i → Z l) : Probe.Law (MarkedSample (M d l i) k) :=
  mix (draws (κ l) (req l i) z)
    (fun p => (tapeSheet (shuffle l i) p.1 p.2).run)

def errorProb (hd : 0 < d) (H : ℕ → ℕ → ℕ) (rev : ∀ l, C l → C l) (l i : ℕ) :=
  avg (tensor (q hd l i)) (fun z => avg (draws (κ l) (req l i) z) (fun p =>
    if feasible (h:=H l i) (rev l) (tapeTag p.1) (shuffle l i (tapeTag p.1) p.2)
      then 0 else (1:ℝ)))

def RareFailure (hd : 0 < d) (H : ℕ → ℕ → ℕ) (rev : ∀ l, C l → C l) :=
  ∀ᶠ l in atTop, Tendsto (errorProb κ req shuffle hd H rev l) atTop (𝓝 0)

#print axioms draws_avg
end Response.ERLower.Macro
