module

public import Response.ER.ReversePrice
public import Response.ERLower.BayesProbe
@[expose] public section

/-! Reverse-half concealment prices complete finite observable tests,
not just the scalar used for its stability proof. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical
noncomputable section
namespace Response.ERLower
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem avg_paid_reweight (μ : Probe.Law X) (r : X → ℝ)
    (hr : ∀ x,0≤r x) (hp : 0<avg μ r) (f : X → ℝ) :
    avg μ r * avg (reweight μ r hr hp) f = avg μ (fun i => r i * f i) := by
  unfold avg
  rw [mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  change avg μ r * (μ.w i*r i/(avg μ r)*f i)=_
  field_simp

theorem paid_reverse_test (μ : Probe.Law X) (r s : X → ℝ)
    (hr : ∀ x,0≤r x) (hs : ∀ x,0≤s x) (hpr : 0<avg μ r) (hps : 0<avg μ s)
    (f : X → ℝ) (hf : ∀ x,|f x|≤1) :
    avg μ r*|avg (reweight μ r hr hpr) f-avg (reweight μ s hs hps) f| ≤
      Reverse.distance μ r s := by
  have he : avg μ r * avg (reweight μ s hs hps) f =
      (avg μ r / avg μ s)*avg μ (fun i => s i*f i) := by
    rw [← avg_paid_reweight μ s hs hps f]
    field_simp
  rw [← abs_of_pos hpr,← abs_mul,mul_sub,avg_paid_reweight μ r hr hpr,he,← Probe.scale,← Reverse.avg_sub]
  apply Reverse.avg_abs
  intro i
  rw [← mul_assoc,← sub_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)).trans_eq (mul_one _)

theorem oscillation_from_anchor (μ : Probe.Law X) (x : X → ℝ) (a : ℝ) :
    avg μ (fun i => avg μ (fun j => |x i-x j|))≤2*avg μ (fun i => |x i-a|) := by
  have H (i : X) : avg μ (fun j => |x i-x j|)≤ |x i-a|+avg μ (fun j => |x j-a|) := by
    have E := Probe.mono μ (fun j => abs_sub_le (x i) a (x j))
    simpa only [Probe.add,avg_const,abs_sub_comm a] using E
  have h := Probe.mono μ H
  rw [Probe.add,avg_const] at h
  linarith only [h]

theorem reverse_anchored_test (μ : Probe.Law X) (ν : Probe.Law Y) {k : ℕ}
    (Xv : X → ℝ) (Yv Vv : Y → ℝ) (w : ℝ → ℝ) (hW : Reverse.Weight w) (hk : 2≤k)
    (hX : ∀ i,Xv i ∈ Set.Icc (0:ℝ) 1)
    (hY : ∀ i,Yv i ∈ Set.Icc (0:ℝ) 1) (hV : ∀ i,Vv i ∈ Set.Icc (0:ℝ) 1)
    (hp : 0<avg ν (fun j => w (Vv j))) (a : ℝ)
    (r s : X → ℝ) (hr : r=fun i => Reverse.tilt ν k w Yv (Xv i))
    (hs : s=fun i => Reverse.tilt ν k w Vv (Xv i))
    (hr0 : ∀ x,0≤r x) (hs0 : ∀ x,0≤s x) (hrp : 0<avg μ r) (hsp : 0<avg μ s)
    (f : X → ℝ) (hf : ∀ x,|f x|≤1) :
    avg μ r * |avg (reweight μ r hr0 hrp) f-avg (reweight μ s hs0 hsp) f| ≤
      176*avg μ (fun i => |Xv i-a|) * avg ν (fun j => |Yv j-Vv j|) := by
  apply (paid_reverse_test μ r s hr0 hs0 hrp hsp f hf).trans
  rw [hr,hs]
  apply (Reverse.stability μ ν hW hk hX hY hV hp).trans
  have h := oscillation_from_anchor μ Xv a
  have hδ := Probe.nonneg ν (fun j => abs_nonneg (Yv j-Vv j))
  calc
    _ ≤ (88*(2*avg μ (fun i => |Xv i-a|)))*avg ν (fun j => |Yv j-Vv j|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hδ
    _ = _ := by ring

def colourWeight {k : ℕ} (a : Option (Fin k)) (x : ℝ) :=
  match a with
  | none => x
  | some _ => (1-x)/(k:ℝ)

theorem colourWeight_unit {k : ℕ} (hk : 1≤k) (a : Option (Fin k)) :
    Reverse.Weight (colourWeight a) := by
  have hK : (1:ℝ)≤k := by exact_mod_cast hk
  have hp : (0:ℝ)<k := by linarith
  cases a
  · exact ⟨fun x hx => hx,fun x hx y hy => le_rfl⟩
  · constructor
    · intro x hx
      exact ⟨div_nonneg (sub_nonneg.mpr hx.2) hp.le,
        (div_le_one hp).mpr (by linarith [hx.1])⟩
    · intro x hx y hy
      change |(1-x)/(k:ℝ)-(1-y)/(k:ℝ)|≤|x-y|
      rw [← sub_div,show (1-x)-(1-y)=y-x by ring,abs_div,
        abs_of_nonneg hp.le,abs_sub_comm y x]
      exact div_le_self (abs_nonneg _) hK

private theorem geometric_le {ρ : ℝ} (h0 : 0≤ρ) (h1 : ρ<1) (n : ℕ) :
    (∑ j ∈ range n,ρ^j)≤1/(1-ρ) := by
  have hh : 0<1-ρ := sub_pos.mpr h1
  induction n with
  | zero => simp [h1.le]
  | succ n ih =>
    rw [sum_range_succ',pow_zero]
    have H : (∑ j ∈ range n,ρ^(j+1)) = ρ*(∑ j ∈ range n,ρ^j) := by simp [pow_succ',mul_sum]
    rw [H]
    calc
      _ ≤ ρ*(1/(1-ρ))+1 := add_le_add (mul_le_mul_of_nonneg_left ih h0) le_rfl
      _ = _ := by field_simp [hh.ne'] <;> ring

theorem sum_past_one_side {ρ B : ℝ} (h0 : 0≤ρ) (h1 : ρ<1) (hB : 0≤B) (n : ℕ)
    (loss : ℕ → ℝ) (h : ∀ j∈range n,loss j≤B*ρ^j) :
    (∑ j ∈ range n,loss j)≤B/(1-ρ) := by
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left (geometric_le h0 h1 n) hB

end Response.ERLower

#print axioms Response.ERLower.paid_reverse_test
#print axioms Response.ERLower.reverse_anchored_test
#print axioms Response.ERLower.colourWeight_unit
#print axioms Response.ERLower.sum_past_one_side
