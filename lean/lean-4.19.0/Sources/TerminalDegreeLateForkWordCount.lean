module

public import TerminalDegreeLongActualExtraCount
public import TerminalDegreeShortSeedWordCount
@[expose] public section

/-! After an early fork word has been fixed, count actual late face
words by their rooted chart. The code retains order; no clock conditioning
or arbitrary choice of additional late boundary labels is needed. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem degree_late_fork_word_count
    {K n L : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hn : 0<(n:ℝ))
    (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D) (hSmall : D^L*t4CutP n≤1)
    (U : Finset ℕ) (hk : U.card+L≤K) (hU : ∀ v∈U,v<n) (w : Fin n)
    (W : Finset (List Offer))
    (hWords : ∀ xs∈W, ∃ (ts : List (ℕ×ℕ×ℕ)) (z y : ℕ),
      ts.length=L ∧ xs.map faceVerts=ts.map (fun q=>{q.1,q.2.1,q.2.2}) ∧
      degreeDagTriples U ts ∧ (∀ v∈ts.map Prod.fst,v<n) ∧
      (∀ v∈ts,edge v.1 v.2.1∈g.toFinset ∧ edge v.1 v.2.2∈g.toFinset) ∧
      z∈U.toList++ts.map Prod.fst ∧ y∈U.toList++ts.map Prod.fst ∧
      z≠y ∧ edge z y∈g.toFinset ∧
      (∀ v∈ts,¬(z∈({v.1,v.2.1,v.2.2}:Finset ℕ)∧y∈({v.1,v.2.1,v.2.2}:Finset ℕ))) ∧
      (∀ v∈ts.map Prod.fst,∃ t,(t=z∨t=y) ∧ ReflTransGen (degreeTripleParent ts) t v)) :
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
    obtain ⟨ts,z,y,hl,hw,hd,hb,hpos,hz,hy,hzy,hxy,hno,hr⟩:=hWords _ xs.2
    obtain ⟨P,f,a,_,hm,hparents,hcount⟩:=
      degree_long_first_extra_cut_chart hCut hn hp hp1 hD hD1 hSmall U hk hU w ts hl hd hb
        hpos z y hz hy hzy hxy hno hr
    refine ⟨⟨(P,a),f⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hcount⟩,hm⟩,?_⟩
    rw [hw]
    unfold degreeRoleDecode
    apply List.ext_get
    · simp [hl]
    · intro j hj hj'
      have hJ : j<L := by simpa [hl] using hj
      have h' := hparents ⟨j,hJ⟩
      simp only [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn]
      change {_,_,_}={_,_,_}
      rw [h'.1,h'.2.1,h'.2.2]
      rfl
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

#print axioms degree_late_fork_word_count
end
end JSP960.TerminalDegreeAdaptive
