module

public import CriticalQuerySupercriticalBitFieldVariance
public import CriticalQuerySupercriticalOneRoundFilter
@[expose] public section

/-! Direct finite reference concentration ingredient for the sampled
one-round degree filter. The TF reweighting is separate. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeDegreeFilterSampleEdges (S : Finset (Finset V)) (w : ↥S→Bool) : Finset (Finset V) :=
  (univ.filter (fun i=>w i=true)).map (Function.Embedding.subtype (fun e=>e∈S))

omit [Fintype V] in
theorem native_degree_filter_sample_insert (S : Finset (Finset V)) (u v : ↥S→Bool) (j : ↥S)
    (h : ∀ i,i≠j→u i=v i) (_hu : u j=false) (hv : v j=true) :
    nativeDegreeFilterSampleEdges S v=insert j.val (nativeDegreeFilterSampleEdges S u) := by
  ext e
  by_cases he : e∈S
  · let i : ↥S := ⟨e,he⟩
    have hI (w : ↥S→Bool) : e∈nativeDegreeFilterSampleEdges S w ↔ w i=true := by
      unfold nativeDegreeFilterSampleEdges
      rw [mem_map]
      constructor
      · rintro ⟨z,hz,hze⟩
        have hz' : z=i := Subtype.ext hze
        simpa only [hz'] using (mem_filter.mp hz).2
      · intro h'
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩
    rw [mem_insert,hI,hI]
    by_cases hi : i=j
    · have heq : e=j.val := congrArg Subtype.val hi
      simp [hi,hv,heq]
    · have hn : e≠j.val := fun hh=>hi (Subtype.ext hh)
      rw [h i hi,or_iff_right hn]
  · have hI (w : ↥S→Bool) : e∉nativeDegreeFilterSampleEdges S w := by
      unfold nativeDegreeFilterSampleEdges
      intro hm
      obtain ⟨z,_,rfl⟩ := mem_map.mp hm
      exact he z.property
    have hj : e≠j.val := fun hh=>he (hh ▸ j.property)
    simp [hI,hj]

theorem native_filter_card_diff_bound {A : Type*} [DecidableEq A] {U W : Finset A}
    (h : U⊆W) (B : ℕ) (hB : (W\U).card≤B) :
    |(W.card:ℝ)-U.card|≤B := by
  have hC := card_le_card h
  have hC' : (U.card:ℝ)≤W.card := by exact_mod_cast hC
  rw [abs_of_nonneg (sub_nonneg.mpr hC'),←Nat.cast_sub hC,←card_sdiff_of_subset h]
  exact_mod_cast hB

set_option maxHeartbeats 3200000 in
theorem native_degree_filter_one_round_variance (S : Finset (Finset V))
    (hS : ∀ e∈S,e.card=2) (d : ℕ) (p : ℝ) (hp : 0≤p) (h1 : p≤1) :
    let P := bitField (E:=↥S) p hp h1
    let U := fun w=>(nativeDegreeFilterVertices (nativeDegreeFilterSampleEdges S w) d).card
    let E := fun w=>(nativeDegreeFilterEdges (nativeDegreeFilterSampleEdges S w) d).card
    nativeFiniteLawVariance P (fun w=>(U w:ℝ))≤(S.card:ℝ)*p*(1-p)*4 ∧
    nativeFiniteLawVariance P (fun w=>(E w:ℝ))≤(S.card:ℝ)*p*(1-p)*((1+2*(d-1):ℕ):ℝ)^2 := by
  dsimp only
  let K := fun w=>(nativeDegreeFilterVertices (nativeDegreeFilterSampleEdges S w) d).card
  let F := fun w=>(nativeDegreeFilterEdges (nativeDegreeFilterSampleEdges S w) d).card
  have hFlip (u v : ↥S→Bool) (j : ↥S) (h : ∀ i,i≠j→u i=v i) (hu : u j=false) (hv : v j=true) :
      |(K v:ℝ)-K u|≤2 ∧ |(F v:ℝ)-F u|≤((1+2*(d-1):ℕ):ℝ) := by
    have hx := native_degree_filter_sample_insert S u v j h hu hv
    have hDeg := native_degree_filter_one_round_influence (nativeDegreeFilterSampleEdges S u)
      j.val (hS _ j.property) d
    unfold K F
    rw [hx]
    have hSub : nativeDegreeFilterSampleEdges S u⊆insert j.val (nativeDegreeFilterSampleEdges S u) := subset_insert _ _
    exact ⟨native_filter_card_diff_bound (native_degree_filter_vertices_mono hSub d) 2 hDeg.1,
      native_filter_card_diff_bound (native_degree_filter_edges_mono hSub d) _ hDeg.2⟩
  have hAll (u v : ↥S→Bool) (j : ↥S) (h : ∀ i,i≠j→u i=v i) :
      |(K u:ℝ)-K v|≤2 ∧ |(F u:ℝ)-F v|≤((1+2*(d-1):ℕ):ℝ) := by
    by_cases he : u j=v j
    · have hh : u=v := by
        funext i
        by_cases hi:i=j
        · simpa [hi] using he
        · exact h i hi
      subst v
      constructor <;> rw [sub_self,abs_zero] <;> positivity
    · cases hu : u j <;> cases hv : v j
      · exact False.elim (he (hu.trans hv.symm))
      · rw [abs_sub_comm (K u:ℝ),abs_sub_comm (F u:ℝ)]
        exact hFlip u v j h hu hv
      · exact hFlip v u j (fun i hi=>(h i hi).symm) hv hu
      · exact False.elim (he (hu.trans hv.symm))
  have hK := native_bernoulli_bitfield_bounded_variance p 2 hp h1 (by norm_num)
    (fun w=>(K w:ℝ)) (fun u v j h=>(hAll u v j h).1)
  have hF := native_bernoulli_bitfield_bounded_variance p (((1+2*(d-1):ℕ):ℝ)) hp h1 (by positivity)
    (fun w=>(F w:ℝ)) (fun u v j h=>(hAll u v j h).2)
  rw [Fintype.card_coe,show (2:ℝ)^2=4 by norm_num] at hK
  rw [Fintype.card_coe] at hF
  exact ⟨hK,hF⟩

#print axioms native_degree_filter_one_round_variance
end
end JSP960.CriticalQuery.FixedSample

