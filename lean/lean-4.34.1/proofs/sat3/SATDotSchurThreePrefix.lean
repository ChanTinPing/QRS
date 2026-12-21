module

public import SATDotSchurThreeTail
public import SATSchurRanges
@[expose] public section

/-! The actual order-three test uses just the prefix of 28 chart nodes. -/

noncomputable section
namespace Response.SATSign.Middle
open Set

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

def shortThreeRows : List SchurNullNodeRow := nullSchurNodeRows3.take 28
private def shortTail : List ℕ := (nullSchurThreeNodes.take 28).tail

theorem test₃_of_short_prices
    (hp : ∀ r ∈ shortThreeRows, ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
      nullSchurChartRead true r.q s x ≤ r.chartPrice s x) : Test₃ := by
  have he : shortThreeRows.map (fun r => 1000000-r.yUnits) = 1000000::shortTail := by decide +kernel
  have hIncl : shortThreeRows ⊆ nullSchurNodeRows3 := List.take_subset _ _
  have hd : ∀ r ∈ shortThreeRows, r.yUnits ≤ 1000000 ∧ r.boundUnits=2700000 := by decide +kernel
  have hF : ∀ n∈1000000::shortTail, nullSchurThreeResponse (node n) ≤ 0.270 := by
    intro n hn
    rw [← he] at hn
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hn
    obtain ⟨hy,hB⟩ := hd row hr
    have hy' : (row.yUnits:ℝ) ≤ 10^6 := by exact_mod_cast hy
    have hq' : row.q ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hy'), sub_le_self _ (by positivity)⟩
    have h := nullSchurNode_response_of_chart row true (Or.inr (hIncl hr)) hq' (hp row hr)
    change nullSchurThreeResponse row.q ≤ _ at h
    rw [hB] at h
    have he' : node (1000000-row.yUnits) = row.q := by
      unfold node SchurNullNodeRow.q
      rw [Nat.cast_sub hy]
      norm_num
      ring
    rw [he']
    linarith only [h]
  intro q hq
  by_cases h : q≤0.033
  · exact DotSchur.third_response_tail ⟨hq.1,h⟩
  have hO : nodeGridOrdered 1000000 shortTail := by decide +kernel
  have h0 : node 1000000 ∈ Ioc (0:ℝ) 1 := by norm_num [node]
  have hq' : q ≤ node 1000000 := by norm_num [node]; exact hq.2
  apply ordered_nodes_cover hO h0 hF hq'
  refine ⟨31698,by decide +kernel,?_⟩
  unfold node
  linarith only [lt_of_not_ge h]

theorem test₃_of_short_rows (h : CertifiedRange nullSchurNodeRows3 true 0 28) : Test₃ := by
  apply test₃_of_short_prices
  intro r hr
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  have hj : j.val<28 := by
    exact j.isLt.trans_le (show shortThreeRows.length≤28 by decide +kernel)
  have ht : j.val<nullSchurNodeRows3.length := by
    rw [show nullSchurNodeRows3.length=39 by decide +kernel]
    omega
  have he : shortThreeRows.get j = nullSchurNodeRows3.getD j.val ⟨0,0,[]⟩ := by
    rw [List.getD_eq_getElem _ _ ht]
    change (nullSchurNodeRows3.take 28)[j.val] = _
    exact List.getElem_take
  obtain ⟨d,n,m,c⟩ := h j.val (Nat.zero_le _) hj
  have hU : ∀ x ∈ shortThreeRows, x.yUnits<10^6 := by decide +kernel
  have hf := hU _ (List.get_mem _ j)
  rw [← he] at c
  exact c.chart hf

end Response.SATSign.Middle
#print axioms Response.SATSign.Middle.test₃_of_short_rows
