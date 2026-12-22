module

public import CriticalQuerySeededReferencePath
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section

def seededReferenceGatedPgw (s T W : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (h : List (IntegerAction W)) : FiniteLaw (IntegerAction W) :=
  if seededReferenceKnown s W h≤T then forestPlantedVisibleKernel s W μ hμ h else dummy none

def seededReferenceOneDebt (r T : ℕ) (q μ : ℝ) : ℝ :=
  2*(r:ℝ)*q^2+((T:ℝ)*q)^2/μ

theorem seeded_reference_uniform_row_hsq (r s T W : ℕ) (hr : 0<r) (hT : 2*T≤r)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) (h : List (IntegerAction W)) :
    let μ := (r:ℝ)*q
    hsq (seededReferenceVisibleKernel r s T W q hq.le hq1.le h)
      (seededReferenceGatedPgw s T W μ (by positivity) h)≤seededReferenceOneDebt r T q μ := by
  dsimp only
  let μ := (r:ℝ)*q
  have hμ : 0<μ := mul_pos (by exact_mod_cast hr) hq
  have hDebt : 0≤seededReferenceOneDebt r T q μ := by unfold seededReferenceOneDebt; positivity
  let m := seededReferenceKnown s W h
  let w := forestPlantedVisibleWidth s W h
  unfold seededReferenceVisibleKernel seededReferenceGatedPgw
  change hsq (if m≤T ∧ w≠0 then _ else _) (if m≤T then _ else _)≤_
  by_cases hm : m≤T
  · rw [ite_eq_left hm,forestPlantedVisibleKernel]
    by_cases hw : w=0
    · rw [ite_eq_left hw,ite_eq_right (fun h=>h.2 hw),hsq_self]
      exact hDebt
    · rw [ite_eq_right hw,ite_eq_left ⟨hm,hw⟩]
      refine (hsq_mapLaw _ _ some).trans ?_
      have hmr : m≤r := hm.trans (by omega)
      have hmR : (m:ℝ)≤T := by exact_mod_cast hm
      have hTR : 2*(T:ℝ)≤r := by exact_mod_cast hT
      have hRate : μ/2 ≤ ((r-m:ℕ):ℝ)*q := by
        rw [Nat.cast_sub hmr]
        unfold μ
        nlinarith only [mul_le_mul_of_nonneg_right hmR hq.le,mul_le_mul_of_nonneg_right hTR hq.le]
      have hh := seeded_reference_count_hsq (r-m) W q μ (μ/2) hq hq1 hμ.le
        (by positivity) hRate (by linarith)
      refine hh.trans ?_
      unfold seededReferenceOneDebt
      rw [Nat.cast_sub hmr,show 2*(μ/2)=μ by ring]
      have hD : ((r:ℝ)-(m:ℝ))*q-μ= -(m:ℝ)*q := by dsimp [μ]; ring
      rw [hD,neg_mul,neg_sq]
      exact add_le_add (by nlinarith only [show 0≤(m:ℝ)*q^2 by positivity])
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hmR hq.le) 2) hμ.le)
  · rw [ite_eq_right hm,ite_eq_right (fun h=>hm h.1),hsq_self]
    exact hDebt

theorem seeded_reference_gated_pgw_path_TV (r s T W H : ℕ) (hr : 0<r) (hT : 2*T≤r)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    let μ := (r:ℝ)*q
    EventTVBound (pathLaw (seededReferenceVisibleKernel r s T W q hq.le hq1.le) [] H).mass
      (pathLaw (seededReferenceGatedPgw s T W μ (by positivity)) [] H).mass
      (Real.sqrt ((H:ℝ)*seededReferenceOneDebt r T q μ)) := by
  dsimp only
  let μ := (r:ℝ)*q
  let e := seededReferenceOneDebt r T q μ
  let K := seededReferenceVisibleKernel r s T W q hq.le hq1.le
  let L := seededReferenceGatedPgw s T W μ (by dsimp [μ]; positivity)
  have hE : 0≤e := by unfold e seededReferenceOneDebt μ; positivity
  have hh (h : List (IntegerAction W)) : hsq (K h) (L h)≤e :=
    seeded_reference_uniform_row_hsq r s T W hr hT q hq hq1 h
  let b (h : List (IntegerAction W)) := ((H-h.length:ℕ):ℝ)*e
  have hB (h : List (IntegerAction W)) (n : ℕ) (hn : h.length+n≤H) : PathBudget K L b h n := by
    induction n generalizing h with
    | zero => exact mul_nonneg (Nat.cast_nonneg _) hE
    | succ n ih =>
      have hLen : H-h.length=(H-(h.length+1))+1 := by omega
      have hhB : b h=(((H-(h.length+1):ℕ):ℝ)*e)+e := by
        simp only [b,hLen,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      refine ⟨?_,fun x=>⟨?_,ih (x::h) (by simp only [List.length_cons]; omega)⟩⟩
      · rw [hhB]
        have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (H-(h.length+1))) hE
        linarith only [hh h, this]
      · change ((H-(h.length+1):ℕ):ℝ)*e≤b h-hsq (K h) (L h)
        rw [hhB]
        linarith only [hh h]
  exact pathLaw_eventTV_of_budget K L b [] H (hB [] H (by simp))

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem seeded_reference_graph_to_gated_pgw (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (T W H : ℕ)
    (hr : 0<R.card) (hT : 2*T≤R.card) (hW : R.card≤W+2)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    let μ := (R.card:ℝ)*q
    EventTVBound
      (mapLaw (bitField (E:=Finset V) q hq.le hq1.le)
        (referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) H 0)).mass
      (pathLaw (seededReferenceGatedPgw roots.length T W μ (by positivity)) [] H).mass
      (Real.sqrt ((H:ℝ)*seededReferenceOneDebt R.card T q μ)) := by
  dsimp only
  rw [seeded_reference_true_count_path R roots hRoots hND T W H hW q hq hq1]
  exact seeded_reference_gated_pgw_path_TV R.card roots.length T W H hr hT q hq hq1

#print axioms seeded_reference_graph_to_gated_pgw
end
end JSP960.CriticalQuery.FixedSample
