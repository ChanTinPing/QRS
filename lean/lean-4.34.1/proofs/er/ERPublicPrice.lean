module

public import ERStitchPrice
public import ERAddRow
public import Response.ERLower.SingleCertified
@[expose] public section

/-! The new degree is observed. Its entropy therefore enters the
enlarged output exactly, even when the conditional laws vary by degree. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S L U : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype Y]
    [Fintype L] [Fintype U] [Nonempty S] [Nonempty A] {rev : A → A} {m h H : ℕ}
    (B : SingleStage rev Z Y S m h H) (star : U → Fin h → A)
    (layout : L × Bool ≃ Fin h)

variable {D : Type} [Fintype D] (q : Probe.Law D) (u : D → Probe.Law U)

def announcedAdd (t : ℕ) := joint q (fun j => B.rowAdd (u j) star layout t)

def addEntropy (t : ℕ) := entropy (B.announcedAdd star layout q u t)

theorem repair_same (p p' : Probe.Law U) (t : ℕ) :
    B.repairEntropy p star layout t = B.repairEntropy p' star layout t := rfl

variable [NeZero H] (p : Probe.Law A) {ρ p₀ : ℝ} (near : B.NearStock p ρ)
    (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)

def publicBill (T : ℕ) := avg q (fun j =>
  B.calibratedPrice p (u j) star layout near hρ h₀ hp₀ T)

theorem public_price (d₀ : D) (T : ℕ) {ε K C r : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hK : (H:ℝ)^h ≤ K) (hCK : C ≤ K)
    (hc : ∀ z : Fin h → A, SATGraph.normalizer p.w z ≤ C) (hr : 0 < r) :
    4*ε^3 * (∑ t ∈ range T, (B.repairEntropy (u d₀) star layout t + entropy q -
      B.addEntropy star layout q u t)) ≤
      4*ε^3 * B.publicBill star layout q u p near hρ h₀ hp₀ T +
        SingleWindowData.rowError H h T ε ((Fintype.card (S × A):ℝ)/H) K r C ρ (ρ/(ρ+p₀)) := by
  let LHS := fun j t => B.repairEntropy (u j) star layout t - entropy (B.rowAdd (u j) star layout t)
  have he (t : ℕ) : B.repairEntropy (u d₀) star layout t + entropy q -
      B.addEntropy star layout q u t = avg q (fun j => LHS j t) := by
    rw [addEntropy,announcedAdd,chain]
    unfold LHS
    rw [SATGraph.avg_sub]
    simp_rw [fun j => B.repair_same star layout (u j) (u d₀) t]
    rw [avg_const]
    ring
  simp_rw [he]
  have sums : (∑ t ∈ range T, avg q (fun j => LHS j t)) =
      avg q (fun j => ∑ t ∈ range T, LHS j t) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
  rw [sums,← Probe.scale]
  refine le_trans (Probe.mono q (fun j =>
    B.price_on_true_base p (u j) star layout near hρ h₀ hp₀ T hε hC hK hCK hc hr)) ?_
  rw [Probe.add,Probe.scale,avg_const]
  exact le_rfl

#print axioms public_price
end Response.ERLower.SingleStage
