module

public import CriticalQueryTrueResidualForestIsolationExact
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_union_pair_overlap_budget {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (U : ι→Finset V) (B : ℕ)
    (hB : ∀ i∈I,∀ j∈I,i≠j → (U i∩U j).card≤B) :
    (I.biUnion U).card≤∑ i∈I,(U i).card ∧
      (∑ i∈I,(U i).card)≤(I.biUnion U).card+I.card^2*B := by
  constructor
  · exact card_biUnion_le
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    have hOld := ih (fun x hx y hy hxy=>hB x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
    have he : U i ∩ I.biUnion U = I.biUnion (fun j=>U i∩U j) := by
      ext x
      simp only [mem_inter,mem_biUnion]
      tauto
    have hInter : (U i∩I.biUnion U).card≤I.card*B := by
      rw [he]
      exact card_biUnion_le.trans ((sum_le_sum (fun j hj=>hB i (mem_insert_self _ _) j
        (mem_insert_of_mem hj) (fun hij=>hi (hij.symm ▸ hj)))).trans_eq (by
          rw [sum_const,nsmul_eq_mul]; rfl))
    have hc := card_union_add_card_inter (U i) (I.biUnion U)
    rw [sum_insert hi,biUnion_insert,card_insert_of_notMem hi]
    have hp : I.card^2*B+I.card*B≤(I.card+1)^2*B := by
      rw [←add_mul]
      apply Nat.mul_le_mul_right
      nlinarith
    omega

theorem forest_neighbor_union_size_budget
    (G : SimpleGraph V) [DecidableRel G.Adj] (H T : Finset V)
    (B : ℕ) (hB : ∀ x∈T,∀ y∈T,x≠y →
      (H.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B) :
    (neighborUnion G H T).card≤∑ x∈T,(H.filter (G.Adj x)).card ∧
    (∑ x∈T,(H.filter (G.Adj x)).card)≤(neighborUnion G H T).card+T.card^2*B := by
  have hh (x y : V) : (H.filter (G.Adj x))∩(H.filter (G.Adj y))=
      H.filter (fun z=>G.Adj x z∧G.Adj y z) := by
    ext z
    simp only [mem_inter,mem_filter]
    tauto
  exact forest_union_pair_overlap_budget T (fun x=>H.filter (G.Adj x)) B
    (fun x hx y hy hxy=>by rw [hh]; exact hB x hx y hy hxy)

def forestIsolationBlocked (G : SimpleGraph V) [DecidableRel G.Adj]
    (H T : Finset V) : ℕ :=
  (neighborUnion G H T \ T).card

theorem forest_isolation_hole_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (H T : Finset V) (hT : T⊆H) :
    (residualClosedHole G H T).card=H.card-T.card-forestIsolationBlocked G H T := by
  unfold forestIsolationBlocked residualClosedHole
  have he : H\(T∪neighborUnion G H T)=(H\T)\(neighborUnion G H T\T) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  have hN : neighborUnion G H T\T⊆H\T := by
    intro x hx
    obtain ⟨y,hy,hA⟩ := mem_biUnion.mp (mem_sdiff.mp hx).1
    exact mem_sdiff.mpr ⟨(mem_filter.mp hA).1,(mem_sdiff.mp hx).2⟩
  rw [he,card_sdiff_of_subset hN,card_sdiff_of_subset hT]

theorem forest_isolation_blocked_degree_error (G : SimpleGraph V) [DecidableRel G.Adj]
    (H T : Finset V) (d σ : ℝ) (B : ℕ)
    (hD : ∀ x∈T,|((H.filter (G.Adj x)).card:ℝ)-d|≤σ)
    (hB : ∀ x∈T,∀ y∈T,x≠y →
      (H.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B) :
    |(forestIsolationBlocked G H T:ℝ)-(T.card:ℝ)*d|≤
      (T.card:ℝ)*σ+(T.card:ℝ)^2*(B:ℝ)+T.card := by
  obtain ⟨hu,hlo⟩ := forest_neighbor_union_size_budget G H T B hB
  have h1 : forestIsolationBlocked G H T≤(neighborUnion G H T).card := card_le_card sdiff_subset
  have h2 : (neighborUnion G H T).card≤forestIsolationBlocked G H T+T.card := by
    unfold forestIsolationBlocked
    have h := card_sdiff_add_card_inter (neighborUnion G H T) T
    have h' := card_le_card (inter_subset_right : neighborUnion G H T∩T⊆T)
    omega
  have hl' : (∑ x∈T,((H.filter (G.Adj x)).card:ℝ))≤
      (forestIsolationBlocked G H T:ℝ)+T.card+(T.card:ℝ)^2*B := by
    exact_mod_cast hlo.trans (Nat.add_le_add_right h2 _)
  have hu' : (forestIsolationBlocked G H T:ℝ)≤∑ x∈T,((H.filter (G.Adj x)).card:ℝ) := by
    exact_mod_cast h1.trans hu
  have hSum : |(∑ x∈T,((H.filter (G.Adj x)).card:ℝ))-(T.card:ℝ)*d|≤(T.card:ℝ)*σ := by
    rw [show (T.card:ℝ)*d=∑ _x∈T,d by rw [sum_const,nsmul_eq_mul],←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=T) hD).trans_eq
      (by rw [sum_const,nsmul_eq_mul]))
  obtain ⟨hL,hU⟩ := abs_le.mp hSum
  apply abs_le.mpr
  constructor
  · linarith only [hL,hl']
  · have hX : 0≤(T.card:ℝ)^2*(B:ℝ)+T.card := by positivity
    linarith only [hU,hu',hX]

theorem forest_isolation_external_log_ratio
    (G : SimpleGraph V) [DecidableRel G.Adj] (H T : Finset V)
    (k B : ℕ) (d σ : ℝ) (hd : 0≤d)
    (hT : T⊆H) (hTk : T.card≤k) (hk : k<H.card)
    (hRoom : 2*forestIsolationBlocked G H T≤H.card-k)
    (hp : d/(H.card:ℝ)≤1/2)
    (hD : ∀ x∈T,|((H.filter (G.Adj x)).card:ℝ)-d|≤σ)
    (hB : ∀ x∈T,∀ y∈T,x≠y → (H.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B) :
    let N := (H.card:ℝ)
    let s := (T.card:ℝ)
    let N₀ : ℝ := ((H.card-T.card:ℕ):ℝ)
    let m : ℝ := ((k-T.card:ℕ):ℝ)
    let b : ℝ := forestIsolationBlocked G H T
    let p := d/N
    let mass := ((residualClosedHole G H T).card.choose (k-T.card):ℝ)/
      ((H.card-T.card).choose (k-T.card):ℝ)
    0<mass ∧ |Real.log (mass/(1-p)^((k-T.card)*T.card))|≤
      m*(2*(b/(N₀-m))^2+b*m/(N₀*(N₀-m)))+
      m/N₀*(s*σ+s^2*(B:ℝ)+s)+m*s*d*s/(N*N₀)+2*m*s*p^2 := by
  dsimp only
  let n := H.card-T.card
  let j := k-T.card
  let u := forestIsolationBlocked G H T
  let N := (H.card:ℝ)
  let s := (T.card:ℝ)
  let N₀ := (n:ℝ)
  let m := (j:ℝ)
  let b := (u:ℝ)
  let p := d/N
  let M := ((n-u).choose j:ℝ)/(n.choose j:ℝ)
  have hnt : j<n := by unfold j n; omega
  have hu : 2*u≤n-j := by unfold n j u; omega
  have hN₀ : 0<N₀ := by unfold N₀; exact_mod_cast (by omega : 0<n)
  have hN : 0<N := by unfold N; exact_mod_cast (by omega : 0<H.card)
  have hNN : N₀=N-s := by unfold N₀ n N s; exact Nat.cast_sub (by omega)
  have hM : 0<M := by
    apply div_pos
    · exact_mod_cast Nat.choose_pos (by omega : j≤n-u)
    · exact_mod_cast Nat.choose_pos hnt.le
  have hp0 : 0≤p := div_nonneg hd hN.le
  have hp' : p≤1/2 := hp
  have hp1 : 0<1-p := by linarith
  rw [forest_isolation_hole_card G H T hT]
  change 0<M ∧ |Real.log (M/(1-p)^(j*T.card))|≤_
  refine ⟨hM,?_⟩
  have hE := forest_hypergeom_avoid_log n u j hnt hu
  change |Real.log M+m*b/N₀|≤m*(2*(b/(N₀-m))^2+b*m/(N₀*(N₀-m))) at hE
  have hB' : |b-s*d|≤s*σ+s^2*(B:ℝ)+s :=
    forest_isolation_blocked_degree_error G H T d σ B hD hB
  have hPert : |m*b/N₀-m*s*p|≤
      m/N₀*(s*σ+s^2*(B:ℝ)+s)+m*s*d*s/(N*N₀) := by
    have hEq : m*b/N₀-m*s*p=(m/N₀)*(b-s*d)+m*s*d*s/(N*N₀) := by
      unfold p
      rw [hNN]
      field_simp [hN.ne',show N-s≠0 by rw [←hNN]; exact hN₀.ne']
      ring
    have hm : 0≤m/N₀ := div_nonneg (Nat.cast_nonneg _) hN₀.le
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    have hC : 0≤m*s*d*s/(N*N₀) := by unfold m s; positivity
    rw [abs_mul,abs_of_nonneg hm,abs_of_nonneg hC]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hB' hm) _
  have hInd := forest_hypergeom_log_atom p hp0 hp'
  have hInd' : |m*s*Real.log (1-p)+m*s*p|≤2*m*s*p^2 := by
    rw [←mul_add,abs_mul,abs_of_nonneg (by unfold m s; positivity)]
    exact (mul_le_mul_of_nonneg_left hInd (by unfold m s; positivity)).trans_eq (by ring)
  rw [Real.log_div hM.ne' (pow_pos hp1 _).ne',Real.log_pow,Nat.cast_mul]
  change |Real.log M-m*s*Real.log (1-p)|≤_
  rw [show Real.log M-m*s*Real.log (1-p)=
    ((Real.log M+m*b/N₀)-(m*b/N₀-m*s*p))-(m*s*Real.log (1-p)+m*s*p) by ring]
  have hAB := (abs_sub (Real.log M+m*b/N₀) (m*b/N₀-m*s*p)).trans (add_le_add hE hPert)
  refine (abs_sub _ _).trans ((add_le_add hAB hInd').trans_eq ?_)
  ring

end
end JSP960.CriticalQuery.FixedSample

