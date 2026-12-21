module

public import ERReportHole
public import Response.ERLower.HeadMoments
@[expose] public section

/-! Under the actual uniform fixed-stock typed matching, distinct named
slots of the same symbol have negatively correlated hole indicators.
The proof permutes only the second slot, keeping the nominated first
slot, all symbol names, and the exact inventory fixed. -/
open scoped Classical BigOperators
open Finset Equiv MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
open Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A S : Type} [Fintype S] [Fintype A] {rev : A → A} {word : S → A} {k : A → ℕ}
  (hv : Function.Involutive rev) [Nonempty (Pool rev word k)]

abbrev Col (word : S → A) (s : A) := {i : S // word i = s}

def hit (P : Pool rev word k) (i : S) : ℝ := if P.val.Hole i then 1 else 0

omit [Fintype A] [Nonempty (Pool rev word k)] in
private theorem hit_self_sq (P : Pool rev word k) (i : S) : hit P i * hit P i = hit P i := by
  unfold hit
  split <;> norm_num

omit [Fintype A] [Nonempty (Pool rev word k)] in
private theorem hits_card (P : Pool rev word k) (s : A) :
    (∑ i : Col word s, hit P i.val) = (k s : ℝ) := by
  let F := (univ : Finset (Col word s)).filter (fun i => P.val.Hole i.val)
  let E : ↥F ≃ P.val.Supply s :=
    { toFun := fun x => ⟨x.val.val,x.val.property,(mem_filter.mp x.property).2⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,mem_filter.mpr ⟨mem_univ _,x.property.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : F.card = k s := (Fintype.card_coe F).symm.trans
    ((Fintype.card_congr E).trans (congrFun P.property s))
  simp only [hit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast he

include hv in
private theorem hit_mean (s : A) (i : Col word s) :
    avg (uniform (Pool rev word k)) (fun P => hit P i.val) =
      (k s : ℝ) / Fintype.card (Col word s) := by
  have e := one_hole_probability (w:=word) (k:=k) hv i.val
  have hc : Fintype.card {j : S // word j = word i.val} = Fintype.card (Col word s) := by
    rw [i.property]
  unfold hit
  rw [e,hc,i.property]

omit [Fintype A] [Nonempty (Pool rev word k)] in
private theorem relabel_hit (g : Shuffle word) (P : Pool rev word k) (i : S) :
    (P.val.relabel g).Hole (g.val i) ↔ P.val.Hole i := by
  constructor
  · intro h j hj
    exact h _ ((P.val.relabel_adj g i j).mpr hj)
  · intro h j hj
    obtain ⟨t,rfl⟩ := g.val.surjective j
    exact h _ ((P.val.relabel_adj g i t).mp hj)

include hv in
private theorem hit_two_exchange (s : A) (i j t : Col word s) (hij : j ≠ i) (hit' : t ≠ i) :
    avg (uniform (Pool rev word k)) (fun P => hit P i.val * hit P j.val) =
      avg (uniform (Pool rev word k)) (fun P => hit P i.val * hit P t.val) := by
  let g := Response.SATGraph.Shuffle.exchange (j.property.trans t.property.symm)
  let e := (Pairing.orbit (k:=k) hv).act g
  have hi : g.val i.val = i.val := by
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hij (Subtype.ext h.symm))
      (fun h => hit' (Subtype.ext h.symm))
  have hj : g.val j.val = t.val := Equiv.swap_apply_left _ _
  have h (P : Pool rev word k) :
      hit P i.val * hit P j.val = hit (e P) i.val * hit (e P) t.val := by
    have h₁ := relabel_hit g P i.val
    have h₂ := relabel_hit g P j.val
    rw [hi] at h₁
    rw [hj] at h₂
    simp [hit,e,h₁,h₂,Pairing.orbit]
  unfold avg
  apply Fintype.sum_equiv e
  intro P
  simp only [uniform]
  rw [h]

include hv in
theorem physical_holes_negative (s : A) (i j : Col word s) (hij : j ≠ i) :
    avg (uniform (Pool rev word k)) (fun P => hit P i.val * hit P j.val) ≤
      ((k s : ℝ) / Fintype.card (Col word s))^2 := by
  let q := uniform (Pool rev word k)
  let n : ℝ := Fintype.card (Col word s)
  let μ : ℝ := (k s : ℝ) / n
  let c := avg q (fun P => hit P i.val * hit P j.val)
  let U := (univ : Finset (Col word s)).erase i
  have hn : 0 < n := by
    unfold n
    have e : Nonempty (Col word s) := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have hn' : (1 : ℝ) < n := by
    unfold n
    have e : Nontrivial (Col word s) := ⟨⟨j,i,hij⟩⟩
    exact_mod_cast Fintype.one_lt_card
  have hm : avg q (fun P => hit P i.val) = μ := hit_mean hv s i
  have hm₁ : μ ≤ 1 := hm ▸ (Probe.mono q
    (fun P => by unfold hit; split <;> norm_num)).trans_eq (avg_const q 1)
  have hu : (U.card : ℝ) = n - 1 := by
    unfold U n
    have e : Nonempty (Col word s) := ⟨i⟩
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),
      Nat.cast_one]
  have each (t : Col word s) (ht : t ∈ U) : avg q (fun P => hit P i.val * hit P t.val) = c :=
    (hit_two_exchange hv s i j t hij (Finset.mem_erase.mp ht).1).symm
  have hsum : (∑ t ∈ U, avg q (fun P => hit P i.val * hit P t.val)) = (n-1)*c := by
    rw [sum_congr rfl each, sum_const, nsmul_eq_mul, hu]
  have ha (P : Pool rev word k) : (∑ t ∈ U, hit P t.val) = (k s : ℝ) - hit P i.val := by
    have eq := sum_erase_add (s := (univ : Finset (Col word s))) (fun t => hit P t.val) (mem_univ i)
    rw [hits_card P s] at eq
    unfold U
    linarith only [eq]
  rw [← avg_finset_sum'] at hsum
  have hp (P : Pool rev word k) : (∑ t ∈ U, hit P i.val * hit P t.val) =
      ((k s : ℝ)-1) * hit P i.val := by
    rw [← mul_sum,ha,mul_sub,hit_self_sq]
    ring
  simp_rw [hp,Probe.scale,hm] at hsum
  have hμ : n*μ = (k s : ℝ) := by unfold μ; field_simp
  have hμ₀ : 0 ≤ μ := by unfold μ; positivity
  change c ≤ μ^2
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn')
  nlinarith only [hsum,hμ,mul_le_mul_of_nonneg_left hm₁ hμ₀]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.physical_holes_negative
