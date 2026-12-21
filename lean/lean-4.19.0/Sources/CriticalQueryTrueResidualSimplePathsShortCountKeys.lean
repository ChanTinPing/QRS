module

public import CriticalQueryTrueResidualSimplePathsShortPhysicalChart
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookPrivateCavity.SameM
open scoped Classical
noncomputable section

/-- A labelled witness key may record two birth-word arms, the free
seed labels and the two defect endpoints simultaneously. A fixed
code/embedding decodes one such key, giving an injective count. -/
theorem path_rooted_key_count_of_codes {X C : Type*} [DecidableEq X] [DecidableEq C]
    {k n : ℕ} (keys : Finset X) (codes : Finset C) (g : Graph)
    (R : Finset (Fin k)) (ρ : Fin k→Fin n) (E : C→Finset (Fin k×Fin k))
    (decode : C→(Fin k→Fin n)→X)
    (hCover : ∀ w∈keys,∃ c∈codes,∃ f∈degreePositiveChartEmbeddings R ρ (E c) g,w=decode c f) :
    (keys.card:ℝ)≤∑ c∈codes,t4RootedTemplateCount R ρ (E c) g := by
  let J := codes.sigma (fun i=>degreePositiveChartEmbeddings R ρ (E i) g)
  let cover (w : keys) : ∃ j∈J,w.val=decode j.1 j.2 := by
    obtain ⟨i,hi,f,hf,h⟩:=hCover w.1 w.2
    exact ⟨⟨i,f⟩,mem_sigma.mpr ⟨hi,hf⟩,h⟩
  let C (w : keys) : J := ⟨Classical.choose (cover w),(Classical.choose_spec (cover w)).1⟩
  have hEq (w : keys) : w.val=decode (C w).1.1 (C w).1.2 := (Classical.choose_spec (cover w)).2
  have hInj : Function.Injective C := by
    intro u v h
    apply Subtype.ext
    rw [hEq u,hEq v,h]
  have hCard := Fintype.card_le_of_injective C hInj
  simp only [Fintype.card_coe] at hCard
  calc
    _≤(J.card:ℝ) := by exact_mod_cast hCard
    _=_ := by simp [J,card_sigma,Nat.cast_sum,degree_positive_chart_card]

abbrev PathShortRoleCode (m : ℕ) :=
    (Fin m→Fin (m+4))×(Fin m→Fin (m+4))×(Fin (m+4)×Fin (m+4))

def pathShortCodeEdges {m : ℕ} (C : PathShortRoleCode m) : Finset (Fin (m+4)×Fin (m+4)) :=
  insert C.2.2 (pathRoleEdges m C.1 C.2.1)

def pathShortLegalCode {m : ℕ} (C : PathShortRoleCode m) : Prop :=
  (∀ i, C.1 i<pathRoleChild m i ∧ C.2.1 i<pathRoleChild m i ∧
    C.1 i≠C.2.1 i ∧ ¬((C.1 i).val<2 ∧ (C.2.1 i).val<2)) ∧
  C.2.2.1<C.2.2.2 ∧ C.2.2∉pathRoleEdges m C.1 C.2.1 ∧
  ¬(C.2.2.1∈pathRoleRootSet m ∧ C.2.2.2∈pathRoleRootSet m)

theorem path_short_legal_code_count
    {X : Type*} [DecidableEq X] {K m n : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hm : m+4≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (z x : Fin n) (keys : Finset X) (decode : PathShortRoleCode m→(Fin (m+4)→Fin n)→X)
    (hCover : ∀ w∈keys,∃ C : PathShortRoleCode m,pathShortLegalCode C ∧
      ∃ f∈degreePositiveChartEmbeddings (pathRoleRootSet m) (pathRootPins z x) (pathShortCodeEdges C) g,
      w=decode C f) :
    (keys.card:ℝ)≤((m+4:ℕ):ℝ)^(2*m+2) * (n:ℝ)^σ * ((n:ℝ)^2*(t4CutP n)^3) * D^m * t4CutP n := by
  let codes := (univ : Finset (PathShortRoleCode m)).filter pathShortLegalCode
  let B := (n:ℝ)^σ * ((n:ℝ)^2*(t4CutP n)^3) * D^m * t4CutP n
  have hC := path_rooted_key_count_of_codes keys codes g (pathRoleRootSet m) (pathRootPins z x)
    pathShortCodeEdges decode (by
      intro w hw
      obtain ⟨C,h,f,hf,he⟩:=hCover w hw
      exact ⟨C,mem_filter.mpr ⟨mem_univ _,h⟩,f,hf,he⟩)
  have hk (C : PathShortRoleCode m) (hC : C∈codes) :
      t4RootedTemplateCount (pathRoleRootSet m) (pathRootPins z x) (pathShortCodeEdges C) g≤B := by
    obtain ⟨hR,ha,haE,hA⟩ := (mem_filter.mp hC).2
    have hRows := path_role_rows m C.1 C.2.1 (fun j=>(hR j).2.2.2)
    exact (path_short_internal_cut_count hCut hm hn hp hp1 hD hD1 _ _ _
      (path_role_edges_earlier m _ _ (fun j=>(hR j).1) (fun j=>(hR j).2.1)) ha haE
      hRows.1 (path_role_no_root_child m _ _) hRows.2 hA
      (path_role_edges_card m _ _ (fun j=>(hR j).2.2.1)) (path_role_root_complement_card m) _).le
  have hc : (codes.card:ℝ)≤((m+4:ℕ):ℝ)^(2*m+2) := by
    have h := card_filter_le (s:=(univ : Finset (PathShortRoleCode m))) pathShortLegalCode
    have hK : (Fintype.card (PathShortRoleCode m):ℝ)=((m+4:ℕ):ℝ)^(2*m+2) := by
      simp only [PathShortRoleCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
      rw [show 2*m+2=m+m+2 by omega,pow_add,pow_add,pow_two]
      ring
    rw [←hK]
    exact_mod_cast (h.trans_eq card_univ)
  calc
    _≤_ := hC
    _≤∑ C∈codes,B := sum_le_sum hk
    _=(codes.card:ℝ)*B := by simp [sum_const,nsmul_eq_mul]
    _≤((m+4:ℕ):ℝ)^(2*m+2)*B := mul_le_mul_of_nonneg_right hc (by unfold B; positivity)
    _=_ := by unfold B; ring

end
end JSP960.TerminalDegreeAdaptive

