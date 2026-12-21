module

public import CriticalQueryTrueResidualSimplePathsLateDichotomy
public import TerminalDegreeShortSeedWordCount
@[expose] public section

/-! After an early fork word has been fixed, count actual late face
words by their rooted chart. The code retains order; no clock conditioning
or arbitrary choice of additional late boundary labels is needed. -/
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem p3_late_fixed_boundary_word_count
    {n L : ℕ} {σ : ℝ} {g : Graph}
    (U : Finset ℕ) (hU : ∀ v∈U,v<n) (w : Fin n)
    (W : Finset (List Offer))
    (hWords : ∀ xs∈W,
      ∃ (P : DegreeRolePlan (U.card+L) L) (f : Fin (U.card+L)→Fin n)
        (a : Fin (U.card+L)×Fin (U.card+L)),
      f∈degreePositiveChartEmbeddings (degreeLateSeedRoles U.card L) (degreeLateBoundaryPins U hU w)
        (insert a (degreeRoleEdges P)) g ∧
      xs.map faceVerts=degreeRoleDecode P f ∧
      t4RootedTemplateCount (degreeLateSeedRoles U.card L) (degreeLateBoundaryPins U hU w)
        (insert a (degreeRoleEdges P)) g < (n:ℝ)^σ) :
    (W.card:ℝ) ≤ (U.card+L:ℝ)^(3*L+2)*(n:ℝ)^σ := by
  classical
  let k := U.card+L
  let R := degreeLateSeedRoles U.card L
  let ρ := degreeLateBoundaryPins (L:=L) U hU w
  let Code := DegreeRolePlan k L × (Fin k×Fin k)
  let E (c : Code) := insert c.2 (degreeRoleEdges c.1)
  let Good := (univ : Finset Code).filter
    (fun c=>t4RootedTemplateCount R ρ (E c) g < (n:ℝ)^σ)
  let J := Good.sigma (fun c=>degreePositiveChartEmbeddings R ρ (E c) g)
  have hCover (xs : W) : ∃ j∈J, xs.val.map faceVerts=degreeRoleDecode j.1.1 j.2 := by
    obtain ⟨P,f,a,hm,hr,hcount⟩:=hWords _ xs.2
    exact ⟨⟨(P,a),f⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hcount⟩,hm⟩,hr⟩
  let f (x : W) : J := ⟨Classical.choose (hCover x),(Classical.choose_spec (hCover x)).1⟩
  have hI : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply degree_offer_face_tape_injective
    have ha := (Classical.choose_spec (hCover a)).2
    have hb := (Classical.choose_spec (hCover b)).2
    change a.val.map faceVerts=degreeRoleDecode (f a).val.1.1 (f a).val.2 at ha
    change b.val.map faceVerts=degreeRoleDecode (f b).val.1.1 (f b).val.2 at hb
    exact ha.trans (h.symm ▸ hb.symm)
  have hCW := Fintype.card_le_of_injective f hI
  simp only [Fintype.card_coe] at hCW
  have hCG : (Good.card:ℝ)≤(k:ℝ)^(3*L+2) := by
    have h := card_le_univ Good
    have hE : Fintype.card Code=k^(3*L+2) := by
      dsimp only [Code,DegreeRolePlan]
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
      rw [pow_add,mul_comm 3 L,pow_mul]
      ring
    rw [hE] at h
    exact_mod_cast h
  calc
    _≤(J.card:ℝ) := by exact_mod_cast hCW
    _=∑ c∈Good,t4RootedTemplateCount R ρ (E c) g := by
      change ((Good.sigma _).card:ℝ)=_
      rw [card_sigma,Nat.cast_sum]
      simp_rw [degree_positive_chart_card]
    _≤(Good.card:ℝ)*(n:ℝ)^σ := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s:=Good) fun i hi=>
          ((mem_filter.mp (show i∈univ.filter (fun c=>t4RootedTemplateCount R ρ (E c) g < (n:ℝ)^σ) from hi)).2).le)
    _≤_ := by simpa only [k,Nat.cast_add] using mul_le_mul_of_nonneg_right hCG (by positivity : 0≤(n:ℝ)^σ)


theorem p3_late_word_count_union
    {n L : ℕ} {σ : ℝ} {g : Graph}
    (V : Finset ℕ) (F : Finset (Finset ℕ)) (hF : ∀ U∈F,U⊆V ∧ U.card≤2*L+2)
    (hV : ∀ v∈V,v<n) (w : Fin n) (W : Finset (List Offer))
    (hWords : ∀ xs∈W,∃ U∈F,∃ (hU : ∀ v∈U,v<n)
      (P : DegreeRolePlan (U.card+L) L) (f : Fin (U.card+L)→Fin n)
      (a : Fin (U.card+L)×Fin (U.card+L)),
      f∈degreePositiveChartEmbeddings (degreeLateSeedRoles U.card L) (degreeLateBoundaryPins U hU w)
        (insert a (degreeRoleEdges P)) g ∧
      xs.map faceVerts=degreeRoleDecode P f ∧
      t4RootedTemplateCount (degreeLateSeedRoles U.card L) (degreeLateBoundaryPins U hU w)
        (insert a (degreeRoleEdges P)) g < (n:ℝ)^σ) :
    (W.card:ℝ) ≤ (F.card:ℝ)*(3*L+2:ℝ)^(3*L+2)*(n:ℝ)^σ := by
  classical
  let good (U : Finset ℕ) (xs : List Offer) :=
    ∃ (hU : ∀ v∈U,v<n) (P : DegreeRolePlan (U.card+L) L)
      (f : Fin (U.card+L)→Fin n) (a : Fin (U.card+L)×Fin (U.card+L)),
      f∈degreePositiveChartEmbeddings (degreeLateSeedRoles U.card L) (degreeLateBoundaryPins U hU w)
        (insert a (degreeRoleEdges P)) g ∧
      xs.map faceVerts=degreeRoleDecode P f ∧
      t4RootedTemplateCount (degreeLateSeedRoles U.card L) (degreeLateBoundaryPins U hU w)
        (insert a (degreeRoleEdges P)) g < (n:ℝ)^σ
  let cells (U : Finset ℕ) := W.filter (good U)
  have hcov : W⊆F.biUnion cells := by
    intro x hx
    obtain ⟨U,hU,hr⟩ := hWords x hx
    exact mem_biUnion.mpr ⟨U,hU,mem_filter.mpr ⟨hx,hr⟩⟩
  have hc (U : Finset ℕ) (hU : U∈F) : ((cells U).card:ℝ) ≤ (3*L+2:ℝ)^(3*L+2)*(n:ℝ)^σ := by
    have hUb : ∀ v∈U,v<n := fun v hv=>hV v ((hF U hU).1 hv)
    have h0 := p3_late_fixed_boundary_word_count U hUb w (cells U) (g:=g) (σ:=σ) (by
      intro x hx
      obtain ⟨_,P,f,a,hf,hm,hc⟩:=(mem_filter.mp hx).2
      exact ⟨P,f,a,hf,hm,hc⟩)
    refine h0.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
    have hC := (hF U hU).2
    have hL : U.card+L≤3*L+2 := by omega
    exact_mod_cast hL
  have h1 := (card_le_card hcov).trans (card_biUnion_le (s:=F) (t:=cells))
  calc
    _≤∑ U∈F,((cells U).card:ℝ) := by exact_mod_cast h1
    _≤∑ U∈F,(3*L+2:ℝ)^(3*L+2)*(n:ℝ)^σ := sum_le_sum hc
    _=_ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

#print axioms p3_late_word_count_union

end
end JSP960.TerminalDegreeAdaptive.ManySpines

