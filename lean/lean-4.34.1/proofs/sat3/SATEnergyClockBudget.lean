module

public import SATEnergyFirstRequest
public import Response.SATGraph.Occupancy
@[expose] public section

/-!
# Soft-cover clock budget: exact proposal tail and Schur row arithmetic

The proposal-tail bound is for true independent proposal flags and does not
require independent incoming requests. The Schur section certifies the
reductions in North II (5)--(9); actual row estimates and the rooted
relay expectation inequality still have to be supplied separately.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER

theorem firstClock_only_noProposals {L : ℕ} (flags : Fin L → Bool)
    (req : BinaryRequests) (h : ∀ i : Fin L, flags i = true → HasRequest req i)
    (hn : firstClock L req = L) : flags = fun _ => false := by
  funext i
  cases hi : flags i
  · rfl
  · have hh := firstClock_le_round i.isLt (h i hi)
    rw [hn] at hh
    exact (not_le_of_gt i.isLt hh).elim

/-- Even if distant requests depend on all flags, a variable that never
adopts cannot have made its own proposal. -/
theorem iid_never_adopt {L : ℕ} (flag : Probe.Law Bool)
    (req : (Fin L → Bool) → BinaryRequests)
    (h : ∀ flags (i : Fin L), flags i = true → HasRequest (req flags) i) :
    Probe.avg (Probe.iid flag (Fin L)) (fun a => if firstClock L (req a) = L then 1 else 0) ≤
      (flag.w false)^L := by
  calc
    _ ≤ Probe.avg (Probe.iid flag (Fin L)) (fun a => if a = fun _ => false then 1 else 0) := by
      apply Probe.mono
      intro a
      by_cases ha : firstClock L (req a) = L
      · rw [ite_eq_left ha, ite_eq_left (firstClock_only_noProposals a _ (h a) ha)]
      · simp only [ha,ite_false]
        split_ifs <;> norm_num
    _ = _ := by
      simp [Probe.avg,Probe.iid,mul_ite]

/-- Exactly the ten witness coefficients above the constant tail. -/
def schurHead (i : Fin 10) : ℝ :=
  (![10000,3556,1848,1178,850,664,546,465,406,360] : Fin 10 → ℝ) i / 10000

def schurLower (i : Fin 10) : ℝ :=
  (![429,267,191,148,120,100,85,74,66,58] : Fin 10 → ℝ) i / 1000

theorem schurLower_nonneg (i : Fin 10) : 0 ≤ schurLower i := by
  fin_cases i <;> norm_num [schurLower]

theorem schur_square_witness (i : Fin 10) :
    (128/10 : ℝ) * (schurLower i)^2 > (97/100 : ℝ) * schurHead i := by
  fin_cases i <;> norm_num [schurLower,schurHead]

/-- The tested row bound and the ten certified moment lower bounds suffice
to infer k ≤ c; this inequality is not another numeric certificate. -/
theorem schur_row_le_moment (i : Fin 10) {d c k : ℝ}
    (hd : (128/10 : ℝ) ≤ d) (hc : schurLower i ≤ c)
    (hrow : d*c*k ≤ (97/100 : ℝ) * schurHead i) : k ≤ c := by
  by_contra! hcontra
  have hc0 := (schurLower_nonneg i).trans hc
  have hd0 : 0 ≤ d := by linarith
  have hsq : (schurLower i)^2 ≤ c^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (add_nonneg hc0 (schurLower_nonneg i))]
  have h1 := mul_le_mul_of_nonneg_right hd (sq_nonneg (schurLower i))
  have h2 := mul_le_mul_of_nonneg_left hsq hd0
  have h3 : d*(c^2) ≤ d*c*k := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hcontra.le (mul_nonneg hd0 hc0)
  exact (not_le_of_gt (schur_square_witness i)) (h1.trans (h2.trans (h3.trans hrow)))

/-- Off-path depletion pays for the newly eligible sibling population.
The algebra needs no sign assumption on the final difference k − loss. -/
theorem schur_compensated (c k δ loss : ℝ) (hc : 0 ≤ c) (hk : k ≤ c)
    (hδ : 0 ≤ δ) (hloss : δ ≤ loss) :
    (c+δ)*(k-loss) ≤ c*k := by
  calc
    _ ≤ (c+δ)*(k-δ) := mul_le_mul_of_nonneg_left (sub_le_sub_left hloss k) (add_nonneg hc hδ)
    _ ≤ _ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hk),sq_nonneg δ]

def schurWitness (n : ℕ) : ℝ :=
  if hn : n < 10 then schurHead ⟨n,hn⟩ else schurHead 9

theorem schur_all_rows {d : ℝ} (hd : (128/10 : ℝ) ≤ d)
    (moment k increase loss : ℕ → ℝ)
    (hm : ∀ i : Fin 10, schurLower i ≤ moment (i.val+1))
    (hhead : ∀ i : Fin 10, d * moment (i.val+1) * k i.val ≤ (97/100 : ℝ) * schurHead i)
    (hδ : ∀ n, 0 ≤ increase n) (hloss : ∀ n, increase n ≤ loss n)
    (hm0 : ∀ n, 0 ≤ moment n) (hk0 : ∀ n, 0 ≤ k n)
    (hmtail : ∀ n ≥ 10, moment (n+1) + increase n ≤ moment 10)
    (hktail : ∀ n ≥ 10, k n ≤ k 9) (n : ℕ) :
    d * (moment (n+1) + increase n) * (k n - loss n) ≤ (97/100 : ℝ) * schurWitness n := by
  have hd0 : 0 ≤ d := by linarith
  rw [mul_assoc]
  by_cases hn : n < 10
  · let i : Fin 10 := ⟨n,hn⟩
    have hkc := schur_row_le_moment i hd (hm i) (hhead i)
    calc
      _ ≤ d*(moment (n+1) * k n) := mul_le_mul_of_nonneg_left
        (schur_compensated _ _ _ _ (hm0 _) hkc (hδ n) (hloss n)) hd0
      _ ≤ _ := by simpa only [← mul_assoc,schurWitness,hn,dite_true] using hhead i
  · have hn' : 10 ≤ n := le_of_not_gt hn
    have hs : k n-loss n ≤ k n := sub_le_self _ ((hδ n).trans (hloss n))
    have hp : 0 ≤ moment (n+1) + increase n := add_nonneg (hm0 _) (hδ _)
    calc
      _ ≤ d*((moment (n+1)+increase n)*k n) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hs hp) hd0
      _ ≤ d*(moment 10*k 9) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hmtail n hn') (hktail n hn') (hk0 _) (hm0 _)) hd0
      _ ≤ _ := by
        have h9 := hhead (9 : Fin 10)
        change d * moment 10 * k 9 ≤ _ at h9
        simpa only [← mul_assoc,schurWitness,hn,dite_false] using h9

/-- The Schur defeat bound applies to a true one-round inequality once
the selected branch kernel has been identified. No iteration through the
entire graph history is used here. -/
theorem weighted_requests_le {X : Type} [Fintype X] (q : Probe.Law X)
    (H C G B : X → ℝ) {rate ρ : ℝ}
    (hH : ∀ x, 1 ≤ H x) (hG : ∀ x, 0 ≤ G x)
    (hHC : ∀ x, H x * C x ≤ 1) (hB : ∀ x, B x ≤ ρ * H x)
    (hr : 0 ≤ rate) (hρ : ρ < 1)
    (hstep : Probe.avg q (fun x => H x*G x) ≤
      rate/2 * Probe.avg q (fun x => H x*C x) + Probe.avg q (fun x => G x*B x)) :
    Probe.avg q G ≤ rate/(2*(1-ρ)) := by
  have ha : Probe.avg q (fun x => H x*C x) ≤ 1 :=
    (Probe.mono q hHC).trans_eq (Probe.avg_const q 1)
  have hb : Probe.avg q (fun x => G x*B x) ≤ ρ * Probe.avg q (fun x => H x*G x) := by
    rw [← Probe.scale]
    apply Probe.mono
    intro x
    rw [mul_comm (H x), ← mul_assoc, mul_comm ρ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB x) (hG x)
  have hh : Probe.avg q G ≤ Probe.avg q (fun x => H x * G x) := by
    apply Probe.mono
    intro x
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hH x) (hG x)
  apply hh.trans
  rw [le_div_iff₀ (by linarith : 0 < 2*(1-ρ))]
  have hc := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ rate/2)
  linarith

#print axioms iid_never_adopt
#print axioms schur_square_witness
#print axioms schur_row_le_moment
#print axioms schur_all_rows
#print axioms weighted_requests_le
end Response.SATModel.EnergyBridge
