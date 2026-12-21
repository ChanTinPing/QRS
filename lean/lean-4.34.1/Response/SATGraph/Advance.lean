module

public import Response.SATGraph.Garden
public import Response.SATGraph.Ledger
@[expose] public section

/-!
# An increment of the deficit for iid public blocks

Both the pre-trial and the post-trial terms refer to the ambient-address
instrument, not a compressed address set with a different law at each
step. The variables on the two sides are honest iid marks, not balanced
multisets or conditioned multinomials.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Slate

open Bipartite
variable {A X D Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {b n m H : ℕ}


namespace Garden
variable {M : Garden A X D b} {d δ c η ε K r : ℝ}
    [Fintype Γ] [Nonempty Γ] [Nonempty A] [NeZero b]
    (s : M.Safe n m H d)
    (loc : Fin n ↪ Γ) (next : Fin (n+1) ↪ Γ)
    (coh : ∀ i, loc i = next i.succ)

def billPair {W I L R J : Type} [Fintype W] [Fintype I] [Fintype L] [Fintype R] [Fintype J]
    {h z : ℕ} (S : Stage A W I L R m h H) (C : Batch A X D h)
    (e : Fin z × Bool ≃ Fin h) (test : J → W → Bool) (μ : Probe.Law J) (t : ℕ) :=
  Profile.entropy (S.pairLaw C e test μ t)

def billPlus {W I L R J : Type} [Fintype W] [Fintype I] [Fintype L] [Fintype R] [Fintype J]
    {h z : ℕ} (S : Stage A W I L R m h H) (C : Batch A X D h)
    (e : Fin z × Bool ≃ Fin h) (test : J → W → Bool) (μ : Probe.Law J) (t : ℕ) :=
  Profile.entropy (S.plusLaw C e test μ t)

def small (t : ℕ) := billPair (stage s) M.extra (layout b)
   (M.test loc) (uniform (Addr Γ A b)) t

def large (t : ℕ) := billPlus (stage s) M.extra (layout b)
   (M.test loc) (uniform (Addr Γ A b)) t

def manage (Γ : Type) [Fintype Γ] (t : ℕ) (c : ℝ) :=
  (stage s).repairFee (Fintype.card (Bits D (Addr Γ A b) n t)) c b

def hide (Γ : Type) [Fintype Γ] (t : ℕ) (δ c η : ℝ) :=
  (stage s).additionFee (Fintype.card (Bits D (Addr Γ A b) (n+1) t))
    (Fintype.card (pairSpace (Slot (n+1) b) (Slot (n+1) b))) (n+1) δ c η t

def stamp (M : Garden A X D b) := Profile.entropy (push M.q M.tag)

theorem recovery (t : ℕ) (hc : 0 ≤ c) :
    M.stamp + logMarks (m+b) b + M.value loc (m+b) t ≤
      small s loc t + manage s Γ t c :=
  (stage s).repair_payment M.extra (layout b) (M.test loc) (uniform (Addr Γ A b)) t
    (Nat.le_add_right b b) encode encode_inj hc

structure Budget (M : Garden A X D b) (n m : ℕ) (d δ c η : ℝ) : Prop where
  hd : 0 ≤ δ
  hu : ∀ a, ((↑(n*b:ℕ):ℝ)-m)*M.p.w a + 2*d + ↑(b+b:ℕ) ≤
    (↑(n*b:ℕ)*M.p.w a-d)*δ
  hc : 0 ≤ c
  hη : 0 ≤ η
  ht : ∀ a, 4*c / √(((m:ℝ)+1)*M.p.w a) ≤ η

include coh in
theorem addition (t : ℕ) (u : M.Budget n m d δ c η) :
    large s loc t ≤ M.value next (m+b+b) t + hide s Γ t δ c η := by
  rw [Nat.add_assoc m b b]
  let τ := cross (iid M.q (Fin (n+1))) (iid (uniform (Addr Γ A b)) (Fin t))
  exact (stage s).addition_payment M.extra (layout b) (M.test loc) (uniform (Addr Γ A b)) t
    τ (slice (moveAddr next)) Prod.fst (fun w => book M.left w.1)
    (fun w => book M.right w.1) (includeSlot (layout b))
    (cut_iid M.q (moveAddr next) t) (fun w i => placed (layout b) M.left M.right w.1 i)
    (send next) (send_inj next) (visible next M.probe M.tag) encode
    (diff_mask loc next coh M.probe M.tag) (cross_first _ _)
    (twice_mean (layout b) M.left M.right M.q M.p M.ml M.mr)
    (N:=n*b) (d:=d) (fun _ hz => ⟨hz.1.1,hz.1.2,hz.2⟩)
    s.gap u.hd u.hu (Classical.choice inferInstance) u.hc u.hη M.hp u.ht

variable [NeZero H]
def quote (T : ℕ) (ε K r : ℝ) :=
  (stage s).charges M.extra (layout b) (M.test loc) (uniform (Addr Γ A b)) T ε K r

def price (T h : ℕ) (ε K r δ c η : ℝ) :=
  quote s loc T ε K r + 4*ε^3 * ((T:ℝ) * boundary m b h +
    (∑ i ∈ range T, manage s Γ i c) + ∑ i ∈ range T, hide s Γ i δ c η)

def deficit (M : Garden A X D b) (loc : Fin n ↪ Γ) (T k h : ℕ) :=
  debt T k h (n*M.stamp) (M.value loc k)

include coh in
theorem increment (T h : ℕ) (u : M.Budget n m d δ c η)
    (hε : 0 ≤ ε) (hK : (H:ℝ)^(b+b) ≤ K)
    (hb : ∀ z : Fin (b+b) → Bool × A, normalizer (fun a => M.p.w a.2) z ≤ K)
    (hr : 0 < r) :
    4*ε^3 * (M.deficit next T (m+b+b) h - M.deficit loc T (m+b) h) ≤
      price s loc T h ε K r δ c η := by
  refine debt_step T m b h (n*M.stamp) ((↑(n+1:ℕ):ℝ)*M.stamp) _ _
    (small s loc) (large s loc) (by positivity) ?_ ?_ ?_
  · exact (stage s).compare M.extra (layout b) (M.test loc) (lookup loc)
      (M.read_slot loc) M.hp T hε hK hb hr
  · have he := sum_le_sum (s:=range T) (fun t _ => recovery s loc t u.hc)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at he
    rw [show (↑(n+1:ℕ):ℝ)*M.stamp - n*M.stamp = M.stamp by push_cast; ring]
    exact he
  · have he := sum_le_sum (s:=range T) (fun t _ => addition s loc next coh t u)
    rw [sum_add_distrib] at he
    exact he

end Garden
end Response.SATGraph.Slate
