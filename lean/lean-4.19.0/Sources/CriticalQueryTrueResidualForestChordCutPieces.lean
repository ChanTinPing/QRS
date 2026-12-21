module

public import CriticalQueryTrueResidualForestChordLongCut
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

def forestChartRootFuel (C : ForestMarkedChart V X) : ℕ→V→V
  | 0, i => i
  | n+1,i => (C.parent i).elim i (forestChartRootFuel C n)

def forestChartRoot (C : ForestMarkedChart V X) (rank : V→ℕ) (i : V) : V :=
  forestChartRootFuel C (rank i+1) i

theorem forest_chart_root_fuel_fixed (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank) (n : ℕ)
    (i : V) (hi : i∈T) (hn : rank i<n) :
    let a := forestChartRootFuel C n i
    a∈T ∧ C.parent a=none := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [forestChartRootFuel]
    cases h : C.parent i with
    | none => exact ⟨hi,h⟩
    | some j =>
      obtain ⟨hj,hr⟩ := hC.1 i hi j h
      exact ih j hj (by omega)

theorem forest_chart_root_fuel_agree (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank)
    (n m : ℕ) (i : V) (hi : i∈T) (hn : rank i<n) (hm : rank i<m) :
    forestChartRootFuel C n i=forestChartRootFuel C m i := by
  induction n generalizing m i with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [forestChartRootFuel,forestChartRootFuel]
      cases h : C.parent i with
      | none => rfl
      | some j =>
        obtain ⟨hj,hr⟩ := hC.1 i hi j h
        exact ih m j hj (by omega) (by omega)

theorem forest_chart_parent_same_piece (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank)
    (i : V) (hi : i∈T) (j : V) (hj : C.parent i=some j) :
    forestChartRoot C rank j=forestChartRoot C rank i := by
  obtain ⟨hj',hr⟩ := hC.1 i hi j hj
  unfold forestChartRoot
  have hI : forestChartRootFuel C (rank i+1) i=forestChartRootFuel C (rank i) j := by
    rw [forestChartRootFuel,hj]
    rfl
  rw [hI]
  exact forest_chart_root_fuel_agree C H T rank hC _ _ j hj' (by omega) hr

def forestChartPiece (C : ForestMarkedChart V X) (T : Finset V) (rank : V→ℕ) (a : V) : Finset V :=
  T.filter (fun i=>forestChartRoot C rank i=a)

def forestChartRoots (C : ForestMarkedChart V X) (T : Finset V) : Finset V :=
  T.filter (fun i=>C.parent i=none)

theorem forest_chart_piece_valid (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank) (a : V) :
    C.Valid H (forestChartPiece C T rank a) rank := by
  refine ⟨?_,fun i hi p hp=>hC.2 i (mem_filter.mp hi).1 p hp⟩
  intro i hi j hPar
  obtain ⟨hT,hRoot⟩ := mem_filter.mp hi
  obtain ⟨hJ,hDep⟩ := hC.1 i hT j hPar
  exact ⟨mem_filter.mpr ⟨hJ,(forest_chart_parent_same_piece C H T rank hC i hT j hPar).trans hRoot⟩,hDep⟩

theorem forest_chart_piece_partition (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank) :
    (forestChartRoots C T).biUnion (forestChartPiece C T rank)=T ∧
    (↑(forestChartRoots C T) : Set V).PairwiseDisjoint (forestChartPiece C T rank) := by
  classical
  constructor
  · ext i
    rw [mem_biUnion]
    constructor
    · rintro ⟨a,ha,hi⟩
      exact (mem_filter.mp hi).1
    · intro hi
      have h := forest_chart_root_fuel_fixed C H T rank hC (rank i+1) i hi (by omega)
      exact ⟨forestChartRoot C rank i,mem_filter.mpr h,mem_filter.mpr ⟨hi,rfl⟩⟩
  · intro a ha b hb hab
    change Disjoint (forestChartPiece C T rank a) (forestChartPiece C T rank b)
    rw [disjoint_left]
    intro i ha hb
    exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

/-- Restricting the product to disconnected pieces is literal
factorization: no projected factor reads a vertex outside its piece. -/
theorem forest_chart_piece_product (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank) (p : Option X) (f : V→X) :
    (∏ i∈T,C.factor p f i) =
      ∏ a∈forestChartRoots C T,∏ i∈forestChartPiece C T rank a,C.factor p f i := by
  classical
  obtain ⟨he,hd⟩ := forest_chart_piece_partition C H T rank hC
  rw [←prod_biUnion hd,he]

theorem forest_chart_piece_factor_support (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank) (a : V) (p : Option X) (f g : V→X)
    (h : ∀ i∈forestChartPiece C T rank a,f i=g i) :
    (∏ i∈forestChartPiece C T rank a,C.factor p f i)=
      ∏ i∈forestChartPiece C T rank a,C.factor p g i := by
  apply prod_congr rfl
  intro i hi
  have hPiece := forest_chart_piece_valid C H T rank hC a
  unfold ForestMarkedChart.factor
  rw [h i hi]
  congr 1
  cases hp : C.parent i with
  | none => rfl
  | some j =>
    have hj := (hPiece.1 i hi j hp).1
    simp [h j hj]

theorem forest_chart_integrate_append (H : Finset X) (S T : List V)
    (W : (V→X)→ℝ) (f : V→X) :
    forestChartIntegrate H (S++T) W f=
      forestChartIntegrate H T (forestChartIntegrate H S W) f := by
  induction S generalizing W with
  | nil => rfl
  | cons v S ih =>
    change forestChartIntegrate H (S++T) (fun g=>∑ z∈H,W (Function.update g v z)) f =
      forestChartIntegrate H T (forestChartIntegrate H S (fun g=>∑ z∈H,W (Function.update g v z))) f
    exact ih _

theorem forest_chart_integrate_mul_right (H : Finset X) (J : List V)
    (A B : (V→X)→ℝ) (hB : ∀ v∈J,∀ f z,B (Function.update f v z)=B f) (f : V→X) :
    forestChartIntegrate H J (fun g=>A g*B g) f=(forestChartIntegrate H J A f)*B f := by
  induction J generalizing A with
  | nil => rfl
  | cons v J ih =>
    rw [forestChartIntegrate,forestChartIntegrate]
    have he : (fun g=>∑ z∈H,A (Function.update g v z)*B (Function.update g v z)) =
        (fun g=>(∑ z∈H,A (Function.update g v z))*B g) := by
      funext g
      simp only [hB v (List.mem_cons_self),sum_mul]
    rw [he]
    exact ih _ (fun v hv=>hB v (List.mem_cons_of_mem _ hv))

theorem forest_chart_integrate_update_off (H : Finset X) (J : List V)
    (A : (V→X)→ℝ) (v : V) (hv : v∉J) (f : V→X) (z : X)
    (hA : ∀ f z,A (Function.update f v z)=A f) :
    forestChartIntegrate H J A (Function.update f v z)=forestChartIntegrate H J A f := by
  induction J generalizing A with
  | nil => exact hA f z
  | cons u J ih =>
    rw [forestChartIntegrate,forestChartIntegrate]
    have huv : u≠v := fun h=>hv (h ▸ List.mem_cons_self)
    apply ih _ (fun h=>hv (List.mem_cons_of_mem _ h))
    intro g y
    apply sum_congr rfl
    intro t ht
    rw [Function.update_comm huv.symm]
    exact hA _ _

/-- The iterated finite label law factors exactly across disjoint,
internally handled coordinate pieces, including arbitrary separate tests. -/
theorem forest_chart_integrate_disjoint_tests (H : Finset X) (J K : List V)
    (A B : (V→X)→ℝ) (hd : List.Disjoint J K)
    (hA : ∀ v∈K,∀ f z,A (Function.update f v z)=A f)
    (hB : ∀ v∈J,∀ f z,B (Function.update f v z)=B f)
    (f : V→X) :
    forestChartIntegrate H (J++K) (fun g=>A g*B g) f =
      forestChartIntegrate H J A f * forestChartIntegrate H K B f := by
  rw [forest_chart_integrate_append]
  have he : forestChartIntegrate H J (fun g=>A g*B g) =
      (fun g=>B g*forestChartIntegrate H J A g) := by
    funext g
    rw [forest_chart_integrate_mul_right H J A B hB,mul_comm]
  rw [he,forest_chart_integrate_mul_right]
  · exact mul_comm _ _
  · intro v hv g z
    exact forest_chart_integrate_update_off H J A v (fun h=>hd h hv) g z (hA v hv)

theorem forest_chart_piece_normalized (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank) :
    ∃ J : List V, J.Nodup ∧ J.toFinset=T ∧
      ∀ (p : Option X),p.elim True (·∈H) →
        ∀ f : V→X, (∀ i,f i∈H) →
          forestChartIntegrate H J (fun g=>∏ i∈T,C.factor p g i) f=1 := by
  obtain ⟨D,S,J,_,_,hSize,hD,hJ,hSet,_,h⟩ :=
    forest_chart_small_mark_projection H C T ∅ rank (empty_subset _) hC
  have hS : S=∅ := card_eq_zero.mp (by simpa using hSize)
  subst S
  refine ⟨J,hJ,by simpa using hSet,?_⟩
  intro p hp f hf
  have hh := h p hp (fun _=>1) (fun _ _ _ _=>rfl) f hf
  change forestChartIntegrate H J (fun g=>(1:ℝ)*∏ i∈T,C.factor p g i) f =
    forestChartWeighted D ∅ p (fun _=>1) f at hh
  simpa only [forestChartWeighted,one_mul,prod_empty] using hh

/-- The two literal cell products, with tests reading only their own
pieces, have exactly independent integrals on the cut chart. -/
theorem forest_chart_distinct_piece_tests (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank) (a b : V) (hab : a≠b)
    (J K : List V) (hJ : ∀ v∈J,v∈forestChartPiece C T rank a)
    (hK : ∀ v∈K,v∈forestChartPiece C T rank b)
    (p : Option X) (Q R : (V→X)→ℝ)
    (hQ : ∀ f g,(∀ i∈forestChartPiece C T rank a,f i=g i) → Q f=Q g)
    (hR : ∀ f g,(∀ i∈forestChartPiece C T rank b,f i=g i) → R f=R g)
    (f : V→X) :
    let A := forestChartWeighted C (forestChartPiece C T rank a) p Q
    let B := forestChartWeighted C (forestChartPiece C T rank b) p R
    forestChartIntegrate H (J++K) (fun g=>A g*B g) f =
      forestChartIntegrate H J A f * forestChartIntegrate H K B f := by
  dsimp only
  have hNo : ∀ i∈forestChartPiece C T rank a,i∉forestChartPiece C T rank b :=
    fun i hi hj=>hab ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  apply forest_chart_integrate_disjoint_tests H J K _ _ (fun v hv hw=>hNo v (hJ v hv) (hK v hw))
  · intro v hv f z
    have h : ∀ i∈forestChartPiece C T rank a,Function.update f v z i=f i :=
      fun i hi=>by
        have he : i≠v := fun he=>by subst i; exact hNo v hi (hK v hv)
        rw [Function.update_of_ne he]
    unfold forestChartWeighted
    rw [hQ _ _ h,forest_chart_piece_factor_support C H T rank hC a p _ _ h]
  · intro v hv f z
    have h : ∀ i∈forestChartPiece C T rank b,Function.update f v z i=f i :=
      fun i hi=>by
        have he : i≠v := fun he=>by subst i; exact hNo v (hJ v hv) hi
        rw [Function.update_of_ne he]
    unfold forestChartWeighted
    rw [hR _ _ h,forest_chart_piece_factor_support C H T rank hC b p _ _ h]

end
end JSP960.CriticalQuery.FixedSample

