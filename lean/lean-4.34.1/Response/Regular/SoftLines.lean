module

public import Response.Regular.NormalizedLine
public import Response.Regular.WordCosts
public import Response.Regular.TransferDeriv
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

def SoftLines (v : Labels C → Labels C → ℝ) (V E : Labels C → ℝ) (ε : ℝ) : Prop :=
  let k := (Fintype.card C:ℝ)
  let z := reciprocalRoot k
  ∀ a, hardPair a = false →
    (∑ b, |v a b|) ≤ 448*k*z*V a ∧
    ∀ c : Labels C → Option C, c = Prod.fst ∨ c = Prod.snd → ∀ i,
      |∑ b ∈ coordLine c i, v a b| ≤ 1056*z*V a + 32*ε*E a

theorem soft_lines {H : Labels C → Labels C → ℝ} {p t ε : ℝ}
    (hp : 0 ≤ p) (hl : p < 1) (hq : 1/2 ≤ q p (Fintype.card C))
    (cap : (q p (Fintype.card C)/(1-p)^2)^2 ≤ 2)
    (ht : 0 < t) (hb : t ≤ 1/2)
    (hk : 16 ≤ (Fintype.card C:ℝ)) (he : 0 ≤ ε) (ep : ε ≤ 1)
    (small : 4/(Fintype.card C:ℝ) ≤ ε*softCut (Fintype.card C))
    (unit : ∑ b, out H b = 1)
    (rows : ∀ i, (∑ j, out H (i,j)) = portMass p i)
    (cols : ∀ j, (∑ i, out H (i,j)) = portMass p j)
    (ph : ∀ i : Option C, portMass p i ≤ 2/(Fintype.card C:ℝ)) :
    let J := tensor (C:=C) (q p (Fintype.card C)) p
    PortSupport H J (pairPort p) →
    (∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a*softCut (Fintype.card C)) (out H b*softCut (Fintype.card C))) →
    let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
    SoftLines (rowShift p T) (basicSize (squarePrice p H) (rowError H J)) (rowError H J) ε := by
  intro J s ready T
  unfold SoftLines
  intro k z a soft
  have n : 0 < k := by unfold k; linarith
  have kk : 1 ≤ k := by linarith
  have qp : 0 < q p (Fintype.card C) := by linarith
  have rh (i) : (∑ j, out H (i,j)) ≤ 2/k := (rows i).trans_le (ph i)
  have ch (i) : (∑ j, out H (j,i)) ≤ 2/k := (cols i).trans_le (ph i)
  have cu : 2/k ≤ 1/8 := (div_le_iff₀ n).mpr (by linarith)
  have jh (a b) : J a b ≤ 2 := (tensor_range hp hl qp.le a b).2.1.trans cap
  have sm (b) : J a b * out H a ≤ ε * softCut (Fintype.card C) := by
    have h : out H a ≤ 2/k :=
      (Finset.single_le_sum (f:=fun j => out H (a.1,j)) (fun _ _ => out_nn s.hx _)
        (Finset.mem_univ a.2)).trans (rh a.1)
    refine le_trans (mul_le_mul (jh a b) h (out_nn s.hx _) (by norm_num)) ?_
    exact le_trans (le_of_eq (show 2*(2/k) = 4/k by ring)) small
  let m := rawRow (cappedTable H J t) H J (pairPort p) (tinyRow H) a
  let y := fun b => J a b * out H b
  let P := fun b => J a b * pairPort p b
  have g := capped_budget ht hb s.sym s.js ready
  obtain ⟨lo,corr⟩ := capped_soft_row s ht hb ready (by linarith) he soft sm
  have nn (b) : 0 ≤ m b :=
    mul_nonneg (mul_nonneg (s.jp _ _) (s.mp _).le) (budget_nonneg s g _ _)
  have floor := hard_normalizer a hp hl hq (out_nn s.hx) unit (fun i => (rh i).trans cu)
    (fun i => (ch i).trans cu) nn lo
  have mass : ∑ b, y b ≤ 2 := by
    refine le_trans (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
      (jh a b) (out_nn s.hx b)) ?_
    rw [← Finset.mul_sum,unit,mul_one]
  have tv := base_variation (out H) (pairPort p) (J a) kk
    (fun b => by rw [abs_of_nonneg (s.jp a b)]; exact jh a b)
  obtain ⟨e1,e2⟩ := row_error_bound s.hx s.jp jh unit a
  obtain ⟨w,f⟩ := normalized_line (D:=∑ b, (out H b - pairPort p b)^2) kk (by positivity) e1 e2 ep m y P (rowShift p T a)
    (fun b => mul_nonneg (s.jp a b) (s.mp b).le) (tensor_unit (sub_pos.mpr hl).ne' qp.ne' a)
    floor (raw_shift H J (cappedTable H J t) (pairPort p) (tinyRow H) a) corr mass tv
  refine ⟨w,?_⟩
  intro c hc i
  obtain ⟨u,v,b⟩ := tensor_lines a hp hl qp.le cap (out_nn s.hx) (fun b => (s.mp b).le)
    (fun l => by simp only [rows,pairPort,← Finset.mul_sum,port_unit qp.ne',mul_one])
    (fun l => by simp only [cols,pairPort,← Finset.sum_mul,port_unit qp.ne',one_mul]) rh ch c hc i
  rw [show 2*(2/k)=4/k by ring] at u v
  exact f _ u v b

end Response.Regular
