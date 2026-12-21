module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterFlatten
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical
noncomputable section
variable {E T : Type} [DecidableEq T]

def Catalog.degreeGateParameterFactors (C : Catalog (E:=E) (T:=T))
    (τ : T) (J : E→T→DegreeGateParameterJet) (e : E) (q : T) : List DegreeGateParameterJet :=
  let u := C.left e q
  let w := C.right e q
  let fac := fun g=>DegreeGateParameterJet.affine 1 (if τ∈C.privateOffers g (some q) then -1 else 0)
  [fac u,fac w] ++ (((C.offers u).erase q).toList.map (fun o=>(J u o).oneSub) ++
    ((C.offers w).erase q).toList.map (fun o=>(J w o).oneSub))

theorem degree_gate_parameter_weighted_flat (C : Catalog (E:=E) (T:=T)) (τ : T)
    (J : E→T→DegreeGateParameterJet) (e : E) (q : T) :
    DegreeGateParameterJet.prod id (C.degreeGateParameterFactors τ J e q) =
    C.degreeGateParameterWeighted τ J e q := by
  simp only [Catalog.degreeGateParameterFactors,DegreeGateParameterJet.prod_append,
    DegreeGateParameterJet.prod_map,Function.id_comp,Catalog.degreeGateParameterWeighted,
    Catalog.degreeGateParameterOmit,Catalog.degreeGateParameterWeight]
  congr 1
  simp [DegreeGateParameterJet.prod,DegreeGateParameterJet.mul_one]

theorem degree_gate_parameter_weighted_bounds (C : Catalog (E:=E) (T:=T)) (τ : T)
    (J : E→T→DegreeGateParameterJet) (e : E) (q : T) (a P Q R B : ℝ)
    (ha : a∈Icc (0:ℝ) 1) (hP : 1≤P) (hQ : 0≤Q) (hR : 0≤R)
    (hB : ∀ e,((C.offers e).card:ℝ)≤ B)
    (hJ : ∀ g o, (J g o).v a∈Icc (0:ℝ) 1 ∧ |(J g o).d a|≤P ∧
      |(J g o).dd a|≤Q ∧ |(J g o).ddd a|≤R) :
    let V := C.degreeGateParameterWeighted τ J e q
    let L := 2+2*B
    |V.v a|≤1 ∧ |V.d a|≤L*P ∧ |V.dd a|≤L*Q+L^2*P^2 ∧
    |V.ddd a|≤L*R+3*L^2*P*Q+L^3*P^3 := by
  intro V L
  let A := C.degreeGateParameterFactors τ J e q
  have hlen : (A.length:ℝ)≤L := by
    have hu := (show (((C.offers (C.left e q)).erase q).card:ℝ)≤(C.offers (C.left e q)).card from
      by exact_mod_cast card_erase_le).trans (hB _)
    have hw := (show (((C.offers (C.right e q)).erase q).card:ℝ)≤(C.offers (C.right e q)).card from
      by exact_mod_cast card_erase_le).trans (hB _)
    simp only [A,Catalog.degreeGateParameterFactors,List.length_append,List.length_map,List.length_cons,
      List.length_nil,zero_add,Finset.length_toList,Nat.cast_add,Nat.cast_one,L]
    linarith only [hu,hw]
  have hP' : 0≤P := zero_le_one.trans hP
  have hF (w : DegreeGateParameterJet) (hw : w∈A) :
      |w.v a|≤1 ∧ |w.d a|≤P ∧ |w.dd a|≤Q ∧ |w.ddd a|≤R := by
    have haff (v : E) : let w := DegreeGateParameterJet.affine 1 (if τ∈C.privateOffers v (some q) then -1 else 0)
        |w.v a|≤1 ∧ |w.d a|≤P ∧ |w.dd a|≤Q ∧ |w.ddd a|≤R := by
      dsimp only [DegreeGateParameterJet.affine]
      split_ifs
      · rw [show 1+ -1*a=1-a by ring,abs_of_nonneg (sub_nonneg.mpr ha.2)]
        simpa using And.intro (show 1-a≤1 by linarith only [ha.1]) ⟨hP,hQ,hR⟩
      · simpa using And.intro hP' ⟨hQ,hR⟩
    have hom (g : E) (o : T) : let w := (J g o).oneSub
        |w.v a|≤1 ∧ |w.d a|≤P ∧ |w.dd a|≤Q ∧ |w.ddd a|≤R := by
      obtain ⟨hm,hd,hdd,hddd⟩ := hJ g o
      simp only [DegreeGateParameterJet.oneSub,abs_neg,abs_of_nonneg (sub_nonneg.mpr hm.2)]
      exact ⟨by linarith only [hm.1],hd,hdd,hddd⟩
    simp only [A,Catalog.degreeGateParameterFactors,List.mem_append,List.mem_map,List.mem_cons,
      List.not_mem_nil,or_false] at hw
    rcases hw with ((rfl|rfl)|⟨o,_,rfl⟩|⟨o,_,rfl⟩)
    · exact haff _
    · exact haff _
    · exact hom _ _
    · exact hom _ _
  have hh := DegreeGateParameterJet.prod_bounds id A a P Q R hP' hQ hR hF
  rw [degree_gate_parameter_weighted_flat C τ J e q] at hh
  refine ⟨hh.1,hh.2.1.trans (by gcongr),hh.2.2.1.trans (by gcongr),hh.2.2.2.trans (by gcongr)⟩

end
end JSP960.BookPrivateCavity
