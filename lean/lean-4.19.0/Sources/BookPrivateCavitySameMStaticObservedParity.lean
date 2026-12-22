module

public import BookPrivateCavitySameMStaticObservedMaskExact
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

theorem incidenceBoundary_mem_count_mod_two (ends : E → Finset V) (S : Finset E) (x : V) :
    x∈incidenceBoundary ends S ↔ (S.filter (fun e=>x∈ends e)).card%2=1 := by
  induction S using Finset.induction_on with
  | empty => simp [incidenceBoundary]
  | @insert e T he ih =>
    rw [incidenceBoundary,Finset.fold_insert he,Finset.mem_symmDiff]
    change (x∈ends e ∧ x∉incidenceBoundary ends T ∨
      x∈incidenceBoundary ends T ∧ x∉ends e) ↔ _
    rw [ih]
    by_cases hx : x∈ends e
    · simp only [hx,true_and,not_true,and_false,or_false,Finset.filter_insert,ite_true]
      rw [Finset.card_insert_of_notMem (fun h=>he (Finset.mem_filter.mp h).1)]
      omega
    · simp [Finset.filter_insert,hx]

variable [Fintype V]

omit [Fintype V] in
theorem outsideEndpoints_mk (x y : V) :
    outsideEndpoints (Sym2.mk x y)={x,y} := by
  rcases endpoints_mk_cases x y with ⟨hx,hy⟩|⟨hx,hy⟩
  · simp [outsideEndpoints,hx,hy]
  · simp [outsideEndpoints,hx,hy,Finset.pair_comm]

theorem outsideGraphOfSet_degree_card (S : Finset (Sym2 V)) (x : V) :
    graphVertexDeg (outsideGraphOfSet S) x=(S.filter (fun e=>x∈outsideEndpoints e)).card := by
  classical
  let T := Finset.univ.filter (fun y : V=>Sym2.mk x y∈S)
  have hImage : T.image (fun y=>Sym2.mk x y)=S.filter (fun e=>x∈outsideEndpoints e) := by
    ext e
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2,by simp [outsideEndpoints_mk]⟩
    · intro h
      obtain ⟨hE,hx⟩ := Finset.mem_filter.mp h
      have he : Sym2.mk (physicalU e) (physicalV e)=e := physicalEndpoints_spec e
      rcases Finset.mem_insert.mp hx with hU|hV
      · refine Finset.mem_image.mpr ⟨physicalV e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        · simpa [hU,he] using hE
        · exact hU ▸ he
      · have hV' := Finset.mem_singleton.mp hV
        refine Finset.mem_image.mpr ⟨physicalU e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        · rw [hV',Sym2.eq_swap,he]
          exact hE
        · exact Sym2.eq_swap.trans (hV' ▸ he)
  rw [←hImage,Finset.card_image_of_injective]
  · unfold graphVertexDeg outsideGraphOfSet T
    simp
  · intro a b h
    rcases Sym2.eq_iff.mp h with hh|hh
    · exact hh.2
    · exact hh.2.trans hh.1

theorem pinnedRows_degree_root (S : Finset (Sym2 V)) (I J : Finset V) (uv b : Bool) :
    graphVertexDeg (pinnedTwoRowGraph S I J uv) (Sum.inr b)=
      (rowChoice I J b).card+(if uv then 1 else 0) := by
  unfold graphVertexDeg
  rw [Fintype.sum_sum_type]
  cases b <;> cases uv <;> simp [pinnedTwoRowGraph,rowChoice,Fintype.univ_bool]

theorem pinnedRows_degree_exterior (S : Finset (Sym2 V)) (I J : Finset V) (uv : Bool) (x : V) :
    graphVertexDeg (pinnedTwoRowGraph S I J uv) (Sum.inl x)=
      (S.filter (fun e=>x∈outsideEndpoints e)).card+(if x∈I then 1 else 0)+(if x∈J then 1 else 0) := by
  have h := outsideGraphOfSet_degree_card S x
  unfold graphVertexDeg at h ⊢
  rw [Fintype.sum_sum_type,←h]
  simp only [outsideGraphOfSet,pinnedTwoRowGraph,Fintype.univ_bool,Finset.mem_singleton,Bool.true_eq_false,
    not_false_eq_true,Finset.sum_insert,Finset.sum_singleton]
  simp [rowChoice,Nat.add_assoc,Function.uncurry]
  change (∑ y, if outsideGraphOfSet S x y = true then 1 else 0) =
    (Finset.univ.filter (fun y => Sym2.mk x y ∈ S)).card
  simp [outsideGraphOfSet]

theorem pinnedRows_exterior_parity (S : Finset (Sym2 V)) (I J p : Finset V) (uv : Bool) :
    (∀ x : V, graphVertexDeg (pinnedTwoRowGraph S I J uv) (Sum.inl x)%2=1 ↔ x∈p) ↔
      symmDiff (incidenceBoundary outsideEndpoints S) (symmDiff I J)=p := by
  rw [Finset.ext_iff]
  simp_rw [pinnedRows_degree_exterior,Finset.mem_symmDiff,incidenceBoundary_mem_count_mod_two]
  constructor <;> intro h x <;> specialize h x
  all_goals
    by_cases hI : x∈I <;> by_cases hJ : x∈J <;> by_cases hp : x∈p <;>
      simp_all <;> omega

end JSP960.BookPrivateCavity.SameM
