module

public import Response.SATGraph.Collapse
public import Response.SATGraph.Close
@[expose] public section

/-!
# One finite bound for the ordinary conditional graph law

The main term is a linear expectation of the response function of two
posterior channels. All loss terms in this inequality are finite,
specified, and independent of the score of any competing channel.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Slate

open Bipartite
variable {A X D Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {b n m H : ℕ}

open Real Stage

private theorem monotone_exposure {Y U V J : Type} [Fintype Y] [Fintype U] [Fintype V]
    [Fintype J] [NeZero H] (B : Stage A X Y U V m b H)
    {ρ θ : ℝ} (v : B.Cover ρ θ) (test : J → X → Bool) (μ : Probe.Law J) (T : ℕ)
    (F G : Reports B.p H → ℝ) (hfg : ∀ x, F x ≤ G x) :
    B.exposure v test μ T F ≤ B.exposure v test μ T G := by
  unfold exposure
  apply Probe.mono
  intro y
  apply scan_mono
  intro u
  exact hfg _

namespace Garden

variable {M : Garden A X D b} [Nonempty A] [NeZero b] [NeZero H]
    {d δ c η ε K r C ρ θ : ℝ}
    {N z T h : ℕ} [NeZero N] [NeZero (h+b)]

structure License (M : Garden A X D b) (H : ℕ) (d ρ θ ε K C r : ℝ) : Prop where
  gap : 2*d ≤ H*ρ
  lo : 0 ≤ θ
  hi : θ ≤ 1
  cap : ∀ a, (1-θ)*(M.p.w a+ρ) ≤ M.p.w a
  small : 0 ≤ C
  sizes : ∀ w : Fin (b+b) → Bool × A, normalizer (fun a => M.p.w a.2) w ≤ C
  clip : C ≤ K
  maxCard : (H:ℝ)^(b+b) ≤ K
  scale : 0 ≤ ε
  floor : 0 < r

omit [Fintype D] [NeZero H] [Nonempty A] [NeZero b] in
theorem ready (s : M.Safe n m H d) (l : M.License H d ρ θ ε K C r) :
    (stage s).Cover ρ θ :=
  ⟨(stage s).near_of_band s.dims (fun _ hz => ⟨hz.1.1,hz.1.2,hz.2⟩) s.gap l.gap,
    l.lo,l.hi,l.cap⟩

variable (R : M.Road z N h d δ c η) (l : M.License (h+b) d ρ θ ε K C r) (T : ℕ)

def instrument (i : ℕ) (F : Reports M.p (h+b) → ℝ) :=
  if a : z ≤ i ∧ i < N then
    let s := R.safe i a.1 a.2
    (stage s).exposure (ready s l) (M.test (locate a.2.le))
      (uniform (Addr (Fin N) A b)) T F
  else 0

def observe (F : Reports M.p (h+b) → ℝ) :=
  ∑ i ∈ Ico z N, instrument R l T i F

def fees (i : ℕ) :=
  if a : z ≤ i ∧ i < N then
    let s := R.safe i a.1 a.2
    (T:ℝ) * boundary (i*b-(h+b)) b h +
    (∑ j ∈ range T, manage s (Fin N) j c) +
    ∑ j ∈ range T, hide s (Fin N) j δ c η
  else 0

def fine (A : Type) [Fintype A] (N b h T : ℕ) (ε K r C ρ θ : ℝ) :=
  tollError (h+b) (b+b) T ε ((Fintype.card (Addr (Fin N) A b):ℝ) / ↑(h+b:ℕ)) K r C ρ θ

def functional (M : Garden A X D b) (H : ℕ) [NeZero H] : Reports M.p H → ℝ :=
  rates M.p M.extra (layout b)

theorem step_cost (i : ℕ) (e : i ∈ Ico z N) :
    toll R T ε K r i ≤ 4*ε^3 * instrument R l T i (M.functional (h+b)) +
      fine A N b h T ε K r C ρ θ + 4*ε^3 * fees R T i := by
  have hi := mem_Ico.mp e
  simp only [toll,instrument,fees,dite_eq_left hi,price]
  exact add_le_add ((stage (R.safe i hi.1 hi.2)).charges_le M.extra (layout b)
    (ready _ l) (M.test (locate hi.2.le)) (uniform (Addr (Fin N) A b)) T
    M.hp l.small l.sizes l.floor l.scale) le_rfl

def ends (M : Garden A X D b) (N h z T : ℕ) (c : ℝ) :=
  ((T:ℝ) * (logVolume (z*b-h) h + log (Fintype.card (Fin z → D))) +
    ∑ t ∈ range T, M.escape (Fin N) N (N*b-h) t c)

theorem ordinary [Nonempty (OpenGraph (Slot N b) h)]
    (hh : h ≤ N*b) (hc : 0 ≤ c) :
    4*ε^3 * ((T:ℝ) * avg (M.publicLaw N)
      (fun x => flatCost (M.graphLaw N (N*b-h) h x))) ≤
      4*ε^3 * observe R l T (M.functional (h+b)) +
      ↑(N-z:ℕ) * fine A N b h T ε K r C ρ θ +
      4*ε^3 * ((∑ i ∈ Ico z N, fees R T i) + M.ends N h z T c) := by
  have h₁ := M.account R T hh hc l.scale l.maxCard (fun w => (l.sizes w).trans l.clip) l.floor
  have h₂ := sum_le_sum (step_cost R l T)
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,← mul_sum,← mul_sum] at h₂
  unfold observe ends
  rw [mul_add (4*ε^3) (∑ i ∈ Ico z N, fees R T i),← add_assoc]
  exact h₁.trans (add_le_add h₂ le_rfl)


variable (F G : Reports M.p (h+b) → ℝ)

theorem observe_le (hfg : ∀ x, F x ≤ G x) :
    observe R l T F ≤ observe R l T G := by
  unfold observe
  refine sum_le_sum fun i hi => ?_
  have hh := mem_Ico.mp hi
  simp only [instrument,dite_eq_left hh]
  exact monotone_exposure (stage (R.safe i hh.1 hh.2)) (ready _ l)
    (M.test (locate hh.2.le)) (uniform (Addr (Fin N) A b)) T F G hfg

theorem observe_add :
    observe R l T (fun x => F x + G x) = observe R l T F + observe R l T G := by
  rw [observe,observe,observe,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [instrument,dite_eq_left (mem_Ico.mp hi),exposure,scan_add,Probe.add]

theorem observe_const (c₀ : ℝ) :
    observe R l T (fun _ => c₀) = ↑(N-z:ℕ) * (T * c₀) := by
  rw [← nsmul_eq_mul,← Nat.card_Ico (a:=z) (b:=N),← sum_const]
  apply sum_congr rfl
  intro i hi
  simp only [instrument,dite_eq_left (mem_Ico.mp hi),exposure,scan_const,avg_const]

theorem observe_scale (c₀ : ℝ) :
    observe R l T (fun x => c₀ * F x) = c₀ * observe R l T F := by
  rw [observe,observe,mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [instrument,dite_eq_left (mem_Ico.mp hi),exposure,scan_scale,Probe.scale]


end Garden
end Response.SATGraph.Slate
