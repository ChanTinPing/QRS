module

public import Response.ERLower.QRSColourGram
@[expose] public section

/-! Exact kernel of the true colouring Gram on finite signed supports.
Features, not list indices, are the degrees of freedom; duplicate
reports must be aggregated before testing for a zero direction. -/
open scoped Classical BigOperators
open Finset Real
noncomputable section
namespace Response.ERLower.QRSColour

variable {I A : Type} [Fintype I] [Fintype A]

def feature (p : I → ℝ) (P : I → A → ℝ) (r : Option A) (i : I) : ℝ :=
  match r with | none => p i | some a => P i a

def featureWord (p : I → ℝ) (P : I → A → ℝ) (L : List (Option A)) (i : I) :=
  (L.map (fun a => feature p P a i)).prod

omit [Fintype I] [Fintype A] in
private theorem word_split (p : I → ℝ) (P : I → A → ℝ) (L : List (Option A)) :
    ∃ (t : ℕ) (C : List A), ∀ i,
      featureWord p P L i=(p i)^t*(C.map (P i)).prod := by
  induction L with
  | nil => exact ⟨0,[],by intro i; simp [featureWord]⟩
  | cons u L ih =>
    obtain ⟨t,C,hC⟩ := ih
    cases u with
    | none =>
      refine ⟨t+1,C,fun i => ?_⟩
      simp only [featureWord,List.map_cons,List.prod_cons,feature,pow_succ]
      change p i*featureWord p P L i=(p i)^t*p i*(List.map (P i) C).prod
      rw [hC i]
      ring
    | some u =>
      refine ⟨t,u::C,fun i => ?_⟩
      simp only [featureWord,List.map_cons,List.prod_cons,feature]
      change P i u*featureWord p P L i=(p i)^t*(P i u*(List.map (P i) C).prod)
      rw [hC i]
      ring

private theorem word_zero_of_edge_zero (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ)
    (hK : 0<K) (hbase : ∀ i j, 0≤K*p i*p j ∧ K*p i*p j<1)
    (hP : ∀ i a,0≤P i a) (hPs : ∀ i, ∑ a,P i a≤1) (hb : Balanced c p P)
    (hz : edgeEnergy K c p P=0) :
    ∀ L, ∑ i,c i*featureWord p P L i=0 := by
  intro L
  obtain ⟨t,C,hC⟩ := word_split p P L
  simp_rw [hC,←mul_assoc]
  rcases C with _ | ⟨a,C⟩
  · simpa using hb.mass (fun x => x^t)
  · rcases C with _ | ⟨b,C⟩
    · simpa using hb.colour (fun x => x^t) a
    · let w : Fin (C.length+2) → A := fun u => (a::b::C).get u
      have hw (i : I) : ((a::b::C).map (P i)).prod=∏ l, P i (w l) := by
        have h := congrArg (fun q : List A => (q.map (P i)).prod) (List.ofFn_get (a::b::C))
        simp only [List.map_ofFn,List.prod_ofFn] at h
        exact h.symm
      simp_rw [hw]
      change tensorMoment c p P t w=0
      by_contra hn
      exact (ne_of_gt (edge_energy_pos_of_moment K c p P hK hbase hP hPs hb hn)) hz

def featureFibre (p : I → ℝ) (P : I → A → ℝ) (i : I) :=
  univ.filter (fun j => (p j,P j)=(p i,P i))

theorem finite_feature_separation (c p : I → ℝ) (P : I → A → ℝ)
    (hz : ∀ L, ∑ j,c j*featureWord p P L j=0) (i : I) :
    ∑ j∈featureFibre p P i,c j=0 := by
  let S := univ.filter (fun j : I => (p j,P j)≠(p i,P i))
  have HD (j : I) (hj : j∈S) : ∃ r, feature p P r i≠feature p P r j := by
    have hj' := (mem_filter.mp hj).2
    by_cases hp : p i=p j
    · have hP : P i≠P j := fun he => hj' (Prod.ext hp.symm he.symm)
      obtain ⟨a,ha⟩ := Function.ne_iff.mp hP
      exact ⟨some a,ha⟩
    · exact ⟨none,hp⟩
  let chooseR (j : I) : Option A := if hj : j∈S then (HD j hj).choose else none
  let g (j x : I) := feature p P (chooseR j) x-feature p P (chooseR j) j
  have H (R : Finset I) (L : List (Option A)) :
      (∑ x,c x*featureWord p P L x*(∏ j∈R,g j x))=0 := by
    induction R using Finset.induction_on generalizing L with
    | empty => simpa using hz L
    | insert v R hv ih =>
      have hr (x : I) :
          c x*featureWord p P L x*(∏ j∈insert v R,g j x) =
          c x*featureWord p P (chooseR v::L) x*(∏ j∈R,g j x) -
          (c x*featureWord p P L x*(∏ j∈R,g j x))*feature p P (chooseR v) v := by
        rw [prod_insert hv]
        simp only [g,featureWord,List.map_cons,List.prod_cons]
        ring
      simp_rw [hr,sum_sub_distrib]
      rw [←Finset.sum_mul,ih,ih,zero_mul,sub_zero]
  have hzS := H S []
  have hprod : (∏ j∈S,g j i)≠0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    simpa only [g,chooseR,dite_eq_left hj,sub_ne_zero] using (HD j hj).choose_spec
  have hrow (x : I) :
      c x*featureWord p P [] x*(∏ j∈S,g j x) =
       if x∈featureFibre p P i then c x*(∏ j∈S,g j i) else 0 := by
    simp only [featureWord,List.map_nil,List.prod_nil,mul_one]
    by_cases hx : x∈featureFibre p P i
    · rw [ite_eq_left hx]
      congr 1
      apply prod_congr rfl
      intro j _
      have he := (mem_filter.mp hx).2
      have hp := congrArg Prod.fst he
      have hP := congrArg Prod.snd he
      unfold g
      congr 1
      cases chooseR j with
      | none => exact hp
      | some a => exact congrFun hP a
    · rw [ite_eq_right hx]
      have hxS : x∈S := by
        simp only [featureFibre,mem_filter,mem_univ,true_and] at hx
        simpa only [S,mem_filter,mem_univ,true_and] using hx
      have hz' : (∏ j∈S,g j x)=0 := by
        rw [←prod_erase_mul _ _ hxS]
        simp [g]
      simp [hz']
  simp_rw [hrow] at hzS
  have hf : univ.filter (fun x => x∈featureFibre p P i)=featureFibre p P i := by
    ext x
    simp
  rw [←sum_filter,hf,←Finset.sum_mul] at hzS
  exact (mul_eq_zero.mp hzS).resolve_right hprod

theorem fibre_test_annihilates (c p : I → ℝ) (P : I → A → ℝ)
    (h : ∀ i, ∑ j∈featureFibre p P i,c j=0) (f : ℝ × (A → ℝ) → ℝ) :
    ∑ i,c i*f (p i,P i)=0 := by
  let g : I → ℝ × (A→ℝ) := fun i => (p i,P i)
  have hg (i : I) (hi : i∈(univ : Finset I)) : g i∈univ.image g := mem_image.mpr ⟨i,hi,rfl⟩
  rw [← sum_fiberwise_of_maps_to hg (fun i => c i*f (g i))]
  apply sum_eq_zero
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  have hr : (∑ j∈univ with g j=g i,c j*f (g j)) =
      (∑ j∈featureFibre p P i,c j)*f (g i) := by
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]
  rw [hr,h,zero_mul]

theorem edge_energy_eq_zero_iff (K : ℝ) (c p : I → ℝ) (P : I → A → ℝ)
    (hK : 0<K) (hbase : ∀ i j, 0≤K*p i*p j ∧ K*p i*p j<1)
    (hP : ∀ i a,0≤P i a) (hPs : ∀ i, ∑ a,P i a≤1) (hb : Balanced c p P) :
    edgeEnergy K c p P=0 ↔ ∀ i, ∑ j∈featureFibre p P i,c j=0 := by
  constructor
  · intro hz i
    exact finite_feature_separation c p P (word_zero_of_edge_zero K c p P hK hbase hP hPs hb hz) i
  · intro hf
    unfold edgeEnergy
    apply sum_eq_zero
    intro i _
    simp_rw [mul_assoc,← Finset.mul_sum]
    have hi := fibre_test_annihilates c p P hf (fun q => kernel K (p i) q.1 (P i) q.2)
    change (∑ j,c j*kernel K (p i) (p j) (P i) (P j))=0 at hi
    rw [hi,mul_zero]

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.finite_feature_separation
#print axioms Response.ERLower.QRSColour.edge_energy_eq_zero_iff