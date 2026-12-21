module

public import ERMixInput
@[expose] public section

/-! A sample includes the Poisson degree, then a finite list of iid
prior and report pairs. The allocation splits a live star uniformly
among its missing colours. It does not modify the message update. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} (hk : 2 ≤ k) (G : Chart.Grid k) (d : ℝ)

abbrev Sample := Σ n : ℕ, Fin n → G.D × G.X

def E (f : Sample G → ℝ) :=
  ∑' n : ℕ, poissonMass d n * avg (iid G.joint (Fin n)) (fun y => f ⟨n,y⟩)

def OK (f : Sample G → ℝ) := ∃ a : ℝ, 1 ≤ a ∧ ∀ s, |f s| ≤ a^(s.1+1)

def product (f : G.D × G.X → ℝ) (s : Sample G) := ∏ i, f (s.2 i)

def A (a : Fin k) := product G (fun z => 1-P G a z)
def AA (a b : Fin k) := product G (fun z => 1-P G a z-P G b z)
def A₀ := product G (fun z => 1-p G z)
def L (a : Fin k) (s : Sample G) := A G a s / A₀ G s

def allocation (a : Fin k) (w : State k) : ℝ :=
  if a ∈ w then 1/(w.card:ℝ) else 0

def letters (s : Sample G) := word G.post (Prod.snd ∘ s.2)
def priors (s : Sample G) := word (G.pre hk) (Prod.fst ∘ s.2)
def X (a : Fin k) (s : Sample G) := Channel.E (letters G s) (allocation a)
def Z (s : Sample G) := Channel.Z (letters G s)
def Z₀ (s : Sample G) := Channel.Z (priors hk G s)
def T (s : Sample G) := Z G s / Z₀ hk G s
def Ta (a : Fin k) (s : Sample G) := X G a s / Z₀ hk G s
def TG (B : Finset (Fin k)) (s : Sample G) := ∑ a ∈ B, Ta hk G a s
def C := E G d (fun s => -Real.log (Z₀ hk G s))

theorem E_prod (f : G.D × G.X → ℝ) :
    E G d (product G f) = Real.exp (d * (avg G.joint f - 1)) := by
  refine Eq.trans ?_ (poisson_pgf d (avg G.joint f)).tsum_eq
  refine tsum_congr fun n => congrArg (poissonMass d n * ·) ?_
  simpa only [product,prod_const,card_univ,Fintype.card_fin] using
    iid_prod_expect G.joint (fun _ : Fin n => f)

theorem E_star :
    E G d (fun s => entropyMass (T hk G s)) =
      ∑' n, poissonMass d n * Chart.star hk n G.law := by
  refine tsum_congr fun n => congrArg (poissonMass d n * ·) ?_
  rw [Chart.star,G.iid_read]
  refine sum_congr rfl fun y _ => congrArg ((iid G.joint (Fin n)).w y * ·) ?_
  change entropyMass (T hk G ⟨n,y⟩) = entropyMass (Chart.ratio hk (G.point ∘ y))
  rw [Chart.ratio,compactOldRatio,G.word_eq]
  rfl

#print axioms E_prod
#print axioms E_star
end Response.ERLower.Mixed
