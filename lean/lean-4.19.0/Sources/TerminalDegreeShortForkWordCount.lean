module

public import TerminalDegreeLateForkWordCount
@[expose] public section

/-! Seed-averaged count for a short first-extra witness. The candidate
root neighbor is retained in the decoded object, so multiplicities of
the same face word at different seeds do not disappear. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def DegreeShortForkChart (g : Graph) {n : ℕ} (u x : Fin n) (m : ℕ) (p : List Offer) : Prop :=
  u≠x ∧ edge u.val x.val∈g.toFinset ∧
  ∃ (ts : List (ℕ×ℕ×ℕ)) (z y : ℕ),
    ts.length=m+1 ∧ p.map faceVerts=ts.map (fun q=>{q.1,q.2.1,q.2.2}) ∧
    degreeDagTriples ({u.val,x.val}:Finset ℕ) ts ∧
    (∀ v∈ts.map Prod.fst,v<n) ∧
    (∀ v∈ts,edge v.1 v.2.1∈g.toFinset ∧ edge v.1 v.2.2∈g.toFinset) ∧
    z∈ts.map Prod.fst ∧ y∈([u.val,x.val]++ts.map Prod.fst) ∧
    z≠y ∧ edge z y∈g.toFinset ∧
    (∀ v∈ts,¬(z∈({v.1,v.2.1,v.2.2}:Finset ℕ)∧y∈({v.1,v.2.1,v.2.2}:Finset ℕ)))

theorem degree_short_fork_word_count
    {K n m : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : m+3≤K) (hn : 0<(n:ℝ))
    (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (u : Fin n) (W : Finset (Fin n×List Offer))
    (hW : ∀ w∈W,DegreeShortForkChart g u w.1 m w.2) :
    (W.card:ℝ)≤(m+3:ℝ)^(3*(m+1)+2)*(n:ℝ)^σ*D^(m+2) := by
  classical
  let k := m+3
  let R := ({degreeShortRoot m}:Finset (Fin k))
  let ρ := degreeInternalShortPins (m:=m) u
  let Code := DegreeRolePlan k (m+1) × (Fin k×Fin k)
  let E (c : Code) := insert c.2 (degreeShortBaseEdges c.1)
  let Good := (univ : Finset Code).filter
    (fun c=>t4RootedTemplateCount R ρ (E c) g<(n:ℝ)^σ*D^(m+2))
  let J := Good.sigma (fun c=>degreePositiveChartEmbeddings R ρ (E c) g)
  have hCover (xs : W) : ∃ j∈J, j.2 (degreeShortSeed m)=xs.val.1 ∧
      xs.val.2.map faceVerts=degreeRoleDecode j.1.1 j.2 := by
    obtain ⟨hu,he,ts,z,y,hl,hw,hd,hb,hpos,hz,hy,hzy,hxy,hno⟩:=hW _ xs.2
    obtain ⟨P,f,a,_,hSeed,_,hm,hparents,hcount⟩:=
      degree_short_first_extra_cut_chart hCut hk hn hp hp1 hD hD1 u xs.val.1 hu he ts hl hd hb
        hpos z y hz hy hzy hxy hno
    refine ⟨⟨(P,a),f⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hcount⟩,hm⟩,hSeed,?_⟩
    rw [hw]
    unfold degreeRoleDecode
    apply List.ext_get
    · simp [hl]
    · intro j hj hj'
      have hJ : j<m+1 := by simpa [hl] using hj
      have h' := hparents ⟨j,hJ⟩
      simp only [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn]
      change {_,_,_}={_,_,_}
      rw [h'.1,h'.2.1,h'.2.2]
      rfl
  let f (x : W) : J := ⟨Classical.choose (hCover x),(Classical.choose_spec (hCover x)).1⟩
  have hI : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    have ha := (Classical.choose_spec (hCover a)).2
    have hb := (Classical.choose_spec (hCover b)).2
    apply Prod.ext
    · have ha' := ha.1
      have hb' := hb.1
      change (f a).val.2 (degreeShortSeed m)=a.val.1 at ha'
      change (f b).val.2 (degreeShortSeed m)=b.val.1 at hb'
      exact ha'.symm.trans (h.symm ▸ hb')
    · apply degree_offer_face_tape_injective
      have ha' := ha.2
      have hb' := hb.2
      change a.val.2.map faceVerts=degreeRoleDecode (f a).val.1.1 (f a).val.2 at ha'
      change b.val.2.map faceVerts=degreeRoleDecode (f b).val.1.1 (f b).val.2 at hb'
      exact ha'.trans (h.symm ▸ hb'.symm)
  have hCW := Fintype.card_le_of_injective f hI
  simp only [Fintype.card_coe] at hCW
  have hCG : (Good.card:ℝ)≤(k:ℝ)^(3*(m+1)+2) := by
    have h := card_le_univ Good
    have hE : Fintype.card Code=k^(3*(m+1)+2) := by
      dsimp only [Code,DegreeRolePlan]
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
      rw [show k*(k*k)=k^3 by ring,show k*k=k^2 by ring,←pow_mul,←pow_add]
    rw [hE] at h
    exact_mod_cast h
  have hB (c : Code) (hc : c∈Good) : t4RootedTemplateCount R ρ (E c) g≤(n:ℝ)^σ*D^(m+2) := by
    exact ((mem_filter.mp (show c∈univ.filter (fun x=>t4RootedTemplateCount R ρ (E x) g<(n:ℝ)^σ*D^(m+2)) from hc)).2).le
  calc
    _≤(J.card:ℝ) := by exact_mod_cast hCW
    _=∑ c∈Good,t4RootedTemplateCount R ρ (E c) g := by
      change ((Good.sigma _).card:ℝ)=_
      rw [card_sigma,Nat.cast_sum]
      simp_rw [degree_positive_chart_card]
    _≤(Good.card:ℝ)*((n:ℝ)^σ*D^(m+2)) := by
      simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hB)
    _≤_ := by
      rw [mul_assoc]
      have h := mul_le_mul_of_nonneg_right hCG (by positivity : 0≤(n:ℝ)^σ*D^(m+2))
      simpa only [k,Nat.cast_add,Nat.cast_ofNat] using h

#print axioms degree_short_fork_word_count
end
end JSP960.TerminalDegreeAdaptive
