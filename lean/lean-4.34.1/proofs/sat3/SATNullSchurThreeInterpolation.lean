module

public import SATNullSchurThreeConvex
public import SATNullInterval
@[expose] public section

/-! Transfer the proper order-three node bounds to the intervening cells. -/

noncomputable section
namespace Response.SATSign
open Set Finset

def cubicChordFactor (r t : ℝ) : ℝ := (1-t+r*t)^3*(1-t+t/r^3)

private theorem cubicChordFactor_deriv (t r : ℝ) (hr : r≠0) :
    deriv (fun r => cubicChordFactor r t) r =
      3*t*(1-t+r*t)^2*(1-t)*(1-(r^4)⁻¹) := by
  have hp : r^3≠0 := pow_ne_zero 3 hr
  have hInv := (HasDerivAt.const_mul t ((hasDerivAt_inv hr).fun_pow 3)).deriv
  unfold cubicChordFactor
  simp (disch := fun_prop (disch := solve_by_elim)) only [deriv_fun_add,deriv_fun_mul,deriv_fun_pow,
    deriv_const,deriv_id'']
  rw [show (fun y : ℝ=>t/y^3)=(fun y=>t*y⁻¹^3) by funext y; simp [div_eq_mul_inv,inv_pow], hInv]
  simp only [Nat.reduceSub,← inv_pow]
  field_simp [hr]
  ring

private theorem cubicChordFactor_antitone {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    AntitoneOn (fun r => cubicChordFactor r t) (Icc (0.8798:ℝ) 1) := by
  have hD (r : ℝ) (hr : r∈Icc (0.8798:ℝ) 1) : DifferentiableAt ℝ (fun r => cubicChordFactor r t) r := by
    have hr₀ := (show (0:ℝ)<0.8798 by norm_num).trans_le hr.1
    have h3 : r^3≠0 := pow_ne_zero 3 hr₀.ne'
    unfold cubicChordFactor
    fun_prop (disch := solve_by_elim)
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun r hr => (hD r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hD r (interior_subset hr)).differentiableWithinAt) ?_
  intro r hr
  have hr' := interior_subset hr
  have hr₀ := (show (0:ℝ)<0.8798 by norm_num).trans_le hr'.1
  rw [cubicChordFactor_deriv t r hr₀.ne']
  have hInv : 1≤(r^4)⁻¹ := by
    have h := (inv_le_inv₀ (show (0:ℝ)<1 by norm_num) (pow_pos hr₀ 4)).mpr
      (pow_le_one₀ hr₀.le hr'.2)
    simpa only [inv_one] using h
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (sq_nonneg _)) (sub_nonneg.mpr ht.2))
    (sub_nonpos.mpr hInv)

private def chordDefect {K : Type*} [Field K] (j : ℕ) : K :=
  let a : K := 1-8798/10000
  let b : K := 1/(8798/10000)^3-1
  match j with
  | 0 => 25/1000
  | 1 => 3*a-b
  | 2 => 3*a*b-3*a^2
  | 3 => a^3-3*a^2*b
  | 4 => a^3*b
  | _ => 0

private theorem cubicChordFactor_first_le {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    cubicChordFactor 0.8798 t≤1.025 := by
  have h := nullPolynomialCheck_sound 4 (chordDefect (K:=ℚ)) 15
    (by decide +kernel : nullPolynomialCheck 4 (chordDefect (K:=ℚ)) 15 0 1=true)
    (show ((0:ℚ):ℝ)≤t by simpa using ht.1)
    (show t≤((1:ℚ):ℝ) by simpa using ht.2)
  have he : nullPolynomial 4 (fun j=>(chordDefect (K:=ℚ) j:ℝ)) t =
      1.025-cubicChordFactor 0.8798 t := by
    norm_num [nullPolynomial,sum_range_succ,chordDefect,cubicChordFactor]
    ring
  rw [he] at h
  exact sub_nonneg.mp h

theorem cubicChordFactor_le {r t : ℝ} (hr : r∈Icc (0.8798:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    cubicChordFactor r t≤1.025 :=
  ((cubicChordFactor_antitone ht) ⟨le_rfl,by norm_num⟩ hr hr.1).trans (cubicChordFactor_first_le ht)

/-- Two bona fide bounds of .270 at adjacent nodes give the .277 bound
throughout their cell at the checked ratio. -/
theorem nullSchurThreeResponse_chord {q₀ q₁ t : ℝ}
    (h₀ : q₀∈Ioc (0:ℝ) 1) (h₁ : q₁∈Ioc (0:ℝ) 1) (hr : q₁/q₀∈Icc (0.8798:ℝ) 1)
    (ht : t∈Icc (0:ℝ) 1)
    (hF₀ : nullSchurThreeResponse q₀≤0.270) (hF₁ : nullSchurThreeResponse q₁≤0.270) :
    nullSchurThreeResponse ((1-t)*q₀+t*q₁)≤0.277 := by
  let q := (1-t)*q₀+t*q₁
  let r := q₁/q₀
  have ht₀ := sub_nonneg.mpr ht.2
  have h₀' : 1-q₀∈Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr h₀.2,by linarith only [h₀.1]⟩
  have h₁' : 1-q₁∈Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr h₁.2,by linarith only [h₁.1]⟩
  have hs : 1-t+t=1 := by ring
  have hC := nullSchurThreeResponse_normalized_convex.2 h₀' h₁' ht₀ ht.1 hs
  simp only [smul_eq_mul] at hC
  have he : 1-((1-t)*(1-q₀)+t*(1-q₁))=q := by unfold q; ring
  rw [he,sub_sub_cancel,sub_sub_cancel] at hC
  have hq : 0<q := by
    by_cases h : t=0
    · simpa [q,h] using h₀.1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht₀ h₀.1.le)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) h₁.1)
  have hR := cubicChordFactor_le hr ht
  have hB : nullSchurThreeResponse q/q^3≤0.270*((1-t)/q₀^3+t/q₁^3) := by
    refine hC.trans ?_
    have hS := add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hF₀ (pow_nonneg h₀.1.le 3)) ht₀)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hF₁ (pow_nonneg h₁.1.le 3)) ht.1)
    convert hS using 1
    ring
  have hqR : q₁=r*q₀ := by unfold r; field_simp [h₀.1.ne']
  have hr₀ : 0<r := (show (0:ℝ)<0.8798 by norm_num).trans_le hr.1
  change nullSchurThreeResponse q≤0.277
  calc
    _ ≤ (0.270*((1-t)/q₀^3+t/q₁^3))*q^3 := (div_le_iff₀ (pow_pos hq 3)).mp hB
    _ = 0.270*cubicChordFactor r t := by
      unfold q cubicChordFactor
      rw [hqR]
      field_simp [h₀.1.ne',hr₀.ne']
    _ ≤ _ := by linarith only [hR]

private def nodeTail : List ℕ :=
  [880000,774400,681472,599695,527732,464404,408676,359635,316478,278501,245081,215671,
   189791,167016,146974,129337,113817,100159,88140,77563,68255,60065,52857,46514,40932,
   36020,31698,27894,24547,21601,19009,16728,14721,12954,11400,10032,8828,7769]

/-- The selected third-order grid, with the complement argument written
in millionths. -/
def nullSchurThreeNodes : List ℕ := 1000000::nodeTail

private def nodeGridOrdered : ℕ→List ℕ→Prop
  | _, [] => True
  | a, b::bs => 0<b ∧ b<a ∧ 8798*a≤10000*b ∧ nodeGridOrdered b bs

private instance nodeGridOrdered_decidable (a : ℕ) (bs : List ℕ) : Decidable (nodeGridOrdered a bs) := by
  induction bs generalizing a with
  | nil => exact isTrue trivial
  | cons b bs ih =>
    letI := ih b
    unfold nodeGridOrdered
    infer_instance

private def node (a : ℕ) : ℝ := (a:ℝ)/10^6

private theorem ordered_nodes_cover {a : ℕ} {bs : List ℕ} (hO : nodeGridOrdered a bs)
    (ha : node a∈Ioc (0:ℝ) 1) (hF : ∀ b∈a::bs, nullSchurThreeResponse (node b)≤0.270)
    {q : ℝ} (hq : q≤node a) (hReach : ∃ b∈a::bs, node b≤q) :
    nullSchurThreeResponse q≤0.277 := by
  induction bs generalizing a with
  | nil =>
    obtain ⟨b,hb,hq'⟩ := hReach
    have h : b=a := List.mem_singleton.mp hb
    subst b
    rw [le_antisymm hq hq']
    exact (hF a (by simp)).trans (by norm_num)
  | cons b bs ih =>
    change 0<b ∧ b<a ∧ 8798*a≤10000*b ∧ nodeGridOrdered b bs at hO
    have hab : node b<node a := div_lt_div_of_pos_right (by exact_mod_cast hO.2.1) (by norm_num)
    have hb : node b∈Ioc (0:ℝ) 1 :=
      ⟨div_pos (Nat.cast_pos.mpr hO.1) (by norm_num),hab.le.trans ha.2⟩
    by_cases hqb : node b≤q
    · let d := node a-node b
      let t := (node a-q)/d
      have hd : 0<d := sub_pos.mpr hab
      have ht : t∈Icc (0:ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hq) hd.le,(div_le_one hd).mpr (by unfold d; linarith only [hqb])⟩
      have ht' : (1-t)*node a+t*node b=q := by
        unfold t
        field_simp [hd.ne']
        unfold d
        ring
      have hr : node b/node a∈Icc (0.8798:ℝ) 1 := by
        refine ⟨(le_div_iff₀ ha.1).mpr ?_,(div_le_one ha.1).mpr hab.le⟩
        have h : (8798:ℝ)*a≤10000*b := by exact_mod_cast hO.2.2.1
        unfold node
        linarith only [h]
      rw [← ht']
      exact nullSchurThreeResponse_chord ha hb hr ht (hF a (by simp)) (hF b (by simp))
    · refine ih hO.2.2.2 hb (fun c hc=>hF c (List.mem_cons_of_mem _ hc)) (le_of_not_ge hqb) ?_
      obtain ⟨c,hc,hcq⟩ := hReach
      rcases List.mem_cons.mp hc with he | ht
      · subst c
        exact (hqb (hab.le.trans hcq)).elim
      · exact ⟨c,ht,hcq⟩

/-- The actual selected third-order response satisfies the full uniform
bound once its 39 proper node inequalities are established. -/
theorem nullSchurThreeResponse_le_of_nodes
    (hF : ∀ n∈nullSchurThreeNodes, nullSchurThreeResponse ((n:ℝ)/10^6)≤0.270)
    {q : ℝ} (hq : q∈Icc (0:ℝ) 1) : nullSchurThreeResponse q≤0.277 := by
  by_cases h : q≤0.008
  · exact nullSchurThreeResponse_tail ⟨hq.1,h⟩
  have hO : nodeGridOrdered 1000000 nodeTail := by decide +kernel
  have h0 : node 1000000∈Ioc (0:ℝ) 1 := by norm_num [node]
  have hq' : q≤node 1000000 := by norm_num [node]; exact hq.2
  apply ordered_nodes_cover hO h0 hF hq'
  refine ⟨7769,by decide +kernel,?_⟩
  unfold node
  linarith only [lt_of_not_ge h]

def nullSchurThreeResponseCost (q : ℝ) : ℝ :=
  (1280036/100000)*nullSchurThreeResponse q*(69/1000+
    (109/1000)*(100*q/(6+94*q))^3+(62/1000)*(100*q/(48+52*q))^3)

/-- The actual scalar Schur comparison from the proper third-order nodes. -/
theorem nullSchurThreeResponse_scalar
    (hF : ∀ n∈nullSchurThreeNodes, nullSchurThreeResponse ((n:ℝ)/10^6)≤0.270)
    {q : ℝ} (hq : q∈Icc (0:ℝ) 1) : nullSchurThreeResponseCost q≤0.9999*nullSchurP₃ q := by
  refine le_trans ?_ (nullSchurThree_scalar hq)
  unfold nullSchurThreeResponseCost nullSchurOrderThree
  have hq₀ := hq.1
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  convert nullSchurThreeResponse_le_of_nodes hF hq using 1
  norm_num

end Response.SATSign
