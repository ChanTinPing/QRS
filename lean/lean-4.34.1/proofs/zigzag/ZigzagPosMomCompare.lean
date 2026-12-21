module

public import ZigzagPosMomGateTests
@[expose] public section

/-! Test comparison independent of the size of the graph or the
sample spaces. No limiting distribution is assumed. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

structure Law where
  ev : (ℝ → ℝ) → ℝ
  plus (f g : ℝ → ℝ) : ev (fun y => f y+g y) = ev f+ev g
  scale (c : ℝ) (f : ℝ → ℝ) : ev (fun y => c*f y) = c*ev f
  mono {f g : ℝ → ℝ} : (∀ y, f y ≤ g y) → ev f ≤ ev g
  unit : ev (fun _ => 1) = 1

def Law.ofMass {I : Type*} [Fintype I] (w y : I → ℝ) (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) :
    Law where
  ev f := ∑ i, w i*f (y i)
  plus f g := by simp only [mul_add,sum_add_distrib]
  scale c f := by simp only [mul_left_comm _ c,mul_sum]
  mono h := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h (y i)) (nn i)
  unit := by simpa only [mul_one] using mass

theorem Law.const (P : Law) (c : ℝ) : P.ev (fun _ => c) = c := by
  simpa only [mul_one,P.unit] using P.scale c (fun _ => 1)

def Fits (P : Law) (S : Finset ℝ) (e : ℝ) := ∀ t ∈ S, |P.ev (test t)-target t| ≤ e

theorem Fits.shrink {P : Law} {S T : Finset ℝ} {e d : ℝ} (h : Fits P T d) (s : S ⊆ T)
    (u : d ≤ e) : Fits P S e := fun t ht => (h t (s ht)).trans u

theorem Combo.certificate {f : ℝ → ℝ} (hf : Combo f) {ε : ℝ} (ep : 0 < ε) :
    ∃ S : Finset ℝ, (∀ t ∈ S, 0 ≤ t) ∧ ∃ e : ℝ, 0 < e ∧
      ∀ P Q : Law, Fits P S e → Fits Q S e → |P.ev f-Q.ev f| ≤ ε := by
  induction hf generalizing ε with
  | atom t ht =>
    refine ⟨{t},by simpa using ht,ε/2,by positivity,fun P Q p q => ?_⟩
    obtain ⟨a,b⟩ := abs_le.mp (p t (mem_singleton_self _))
    obtain ⟨c,d⟩ := abs_le.mp (q t (mem_singleton_self _))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  | @add f g _ _ ih ig =>
    obtain ⟨S,s,d,dn,u⟩ := ih (show 0 < ε/2 by positivity)
    obtain ⟨T,t,e,en,v⟩ := ig (show 0 < ε/2 by positivity)
    refine ⟨S ∪ T,fun a h => (mem_union.mp h).elim (s a) (t a),min d e,lt_min dn en,fun P Q p q => ?_⟩
    have a := u P Q (p.shrink subset_union_left (min_le_left ..)) (q.shrink subset_union_left (min_le_left ..))
    have b := v P Q (p.shrink subset_union_right (min_le_right ..)) (q.shrink subset_union_right (min_le_right ..))
    rw [P.plus,Q.plus,show P.ev f+P.ev g-(Q.ev f+Q.ev g) = (P.ev f-Q.ev f)+(P.ev g-Q.ev g) by ring]
    exact (abs_add_le ..).trans (by linarith only [a,b])
  | @scale c f _ ih =>
    obtain ⟨S,s,d,dn,u⟩ := ih (show 0 < ε/(|c|+1) by positivity)
    refine ⟨S,s,d,dn,fun P Q p q => ?_⟩
    rw [P.scale,Q.scale,← mul_sub,abs_mul]
    have e := (le_div_iff₀ (by positivity)).mp (u P Q p q)
    linarith only [e,abs_nonneg (P.ev f-Q.ev f)]

#print axioms Combo.certificate

theorem shifted_event (z : ℝ) {δ ε : ℝ} (dp : 0 < δ) (ep : 0 < ε) :
    ∃ S : Finset ℝ, (∀ t ∈ S, 0 ≤ t) ∧ ∃ e : ℝ, 0 < e ∧
      ∀ P Q : Law, Fits P S e → Fits Q S e →
        P.ev (step (z+δ)) ≤ Q.ev (step (z-δ)) + ε := by
  have ee : 0 < ε/5 := by positivity
  obtain ⟨j,jh⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 0.9) (by norm_num)).eventually (gt_mem_nhds ee)).exists
  obtain ⟨r,large,small⟩ := factor_small (δ:=δ) j z ee
  obtain ⟨S,s,d,dn,c⟩ := (combo_gate r j z dp).certificate ee
  let t := rate r j δ
  have tn : 0 ≤ t := by unfold t rate slope; positivity
  refine ⟨insert t S,?_,min d 1,lt_min dn zero_lt_one,fun P Q p q => ?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|h
    · exact tn
    exact s _ h
  have p₁ := p.shrink (subset_insert t S) (min_le_left ..)
  have p₂ := q.shrink (subset_insert t S) (min_le_left ..)
  have price := (abs_le.mp (c P Q p₁ p₂)).2
  have tr : Q.ev (test t) ≤ 2*target t := by
    have pos : 1 ≤ target t := one_le_exp_iff.mpr (by positivity)
    have b := (abs_le.mp (q t (mem_insert_self ..))).2.trans (min_le_right ..)
    linarith
  have lower := P.mono (f:=step (z+δ)) (g:=fun y => gate r j z δ y+0.9^j)
    (fun y => gate_lower r j dp z y large)
  have upper := Q.mono (f:=gate r j z δ) (g:=fun y =>
    step (z-δ) y+0.9^j+factor r j z δ*test t y) (fun y => gate_upper r j dp z y large)
  rw [P.plus,P.const] at lower
  rw [Q.plus,Q.plus,Q.const,Q.scale] at upper
  have cost := mul_le_mul_of_nonneg_left tr (show 0 ≤ factor r j z δ by unfold factor; positivity)
  change factor r j z δ*target t ≤ ε/5 at small
  linarith only [lower,upper,cost,small,price,jh]

#print axioms shifted_event
end CountGate

end Response.Zigzag.Replica.FibreRepair
