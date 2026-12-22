module


public import BookPrivateCavitySameMStaticObservedCrossGate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_getElem_zero (N : V→Finset V) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom N k x w) : w[0]'(by have := hostWalk_length N h; omega)=x := by
  cases h <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_next_mem (N : V→Finset V) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom N k x w) (i : ℕ) (hi : i+1<w.length) :
    w[i+1]∈N (w[i]'(by omega)) := by
  induction h generalizing i with
  | zero => simp at hi
  | @next k x y w hy hw ih =>
    cases i with
    | zero => simpa [hostWalk_getElem_zero N hw] using hy
    | succ i =>
      simpa using ih i (by simpa using hi)

def cycleSuccessor (L : ℕ) (i : Fin L) : Fin L :=
  if h : i.val+1<L then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

def closedCycleInjection {L : ℕ} (N : V→Finset V) (f : Fin L↪V) : Prop :=
  ∀ i,f (cycleSuccessor L i)∈N (f i)

noncomputable def cycleEmbeddings {L : ℕ} (N : V→Finset V) : Finset (Fin L↪V) := by
  classical
  exact Finset.univ.filter (closedCycleInjection N)

theorem ordinaryCycle_roster_le_embeddingCount (N : V→Finset V) (L : ℕ) (hL : 1≤L) :
    (simpleCycleTailRoster N L).card ≤
      (cycleEmbeddings (L:=L) N).card := by
  classical
  have hdata {w : List V} (hw : w∈simpleCycleTailRoster N L) : w.length=L ∧ w.Nodup := by
    obtain ⟨x,hp,hn,_⟩ := (simpleCycleTailRoster_mem N L w).mp hw
    have hl := hostWalk_length N hp
    exact ⟨by omega,hn⟩
  let f (w : List V) (hw : w∈simpleCycleTailRoster N L) : Fin L↪V :=
    ⟨fun i=>w[i.val]'(by have := (hdata hw).1; omega), fun i j hij => Fin.ext (by
      have h := (List.nodup_iff_injective_getElem.mp (hdata hw).2)
        (a₁:=⟨i.val,by have := (hdata hw).1; omega⟩) (a₂:=⟨j.val,by have := (hdata hw).1; omega⟩) hij
      exact congrArg (fun a : Fin w.length => a.val) h)⟩
  by_cases hEmpty : (simpleCycleTailRoster N L).Nonempty
  · obtain ⟨w₀,hw₀⟩ := hEmpty
    let F (w : List V) := if hw : w∈simpleCycleTailRoster N L then f w hw else f w₀ hw₀
    refine Finset.card_le_card_of_injOn F ?_ ?_
    · intro w hw
      have hw' : w∈simpleCycleTailRoster N L := hw
      simp only [F,dite_eq_left hw',cycleEmbeddings]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro i
      obtain ⟨x,hp,hn,hc⟩ := (simpleCycleTailRoster_mem N L w).mp hw
      have hLen := (hdata hw).1
      unfold cycleSuccessor
      split
      · rename_i hi
        exact hostWalk_next_mem N hp i.val (by omega)
      · rename_i hi
        have hwne : w≠[] := List.ne_nil_of_length_pos (by omega)
        have hLast : w.getLastD x=w[i.val]'(by omega) := by
          rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast hwne,Option.getD_some,List.getLast_eq_getElem]
          congr 1
          omega
        change w[0]'(by omega) ∈ N (w[i.val]'(by omega))
        rw [hostWalk_getElem_zero N hp,← hLast]
        exact hc
    · intro a ha b hb hab
      have ha' : a∈simpleCycleTailRoster N L := ha
      have hb' : b∈simpleCycleTailRoster N L := hb
      simp only [F,dite_eq_left ha',dite_eq_left hb'] at hab
      apply List.ext_getElem ((hdata ha).1.trans (hdata hb).1.symm)
      intro i hi hj
      have he := DFunLike.congr_fun hab (⟨i,by rw [←(hdata ha).1]; exact hi⟩ : Fin L)
      exact he
  · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty,Finset.card_empty]
    exact Nat.zero_le _

noncomputable def closedCycleInjectionB {L : ℕ} (N : V→Finset V) (f : Fin L↪V) : Bool := by
  classical
  exact decide (closedCycleInjection N f)

theorem trueOrdinaryCycle_upper_of_positive {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (L : ℕ) (hL : 1≤L) (q : ℝ) (hq : 0≤q)
    (hQuery : ∀ f : Fin L↪(V⊕Bool),
      weightedTest P (fun G => closedCycleInjectionB (fullNeighbors G.1) f) ≤ q) :
    ∑ G,P G*((simpleCycleTailRoster (fullNeighbors G.1) L).card:ℝ) ≤
      (Fintype.card (V⊕Bool):ℝ)^L*q := by
  classical
  refine le_trans (b:=∑ G, P G*((cycleEmbeddings (L:=L) (fullNeighbors G.1)).card:ℝ)) (Finset.sum_le_sum (fun G _ => mul_le_mul_of_nonneg_left
    (by exact_mod_cast ordinaryCycle_roster_le_embeddingCount (fullNeighbors G.1) L hL) (hP G))) ?_
  have hSum : ∑ G,P G*((cycleEmbeddings (L:=L) (fullNeighbors G.1)).card:ℝ)=
      ∑ f : Fin L↪(V⊕Bool), weightedTest P (fun G => closedCycleInjectionB (fullNeighbors G.1) f) := by
    simp only [cycleEmbeddings,Finset.card_filter, Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.mul_sum,weightedTest]
    rw [Finset.sum_comm]
    congr 1
    funext f
    apply Finset.sum_congr rfl
    intro G _
    by_cases h : closedCycleInjection (fullNeighbors G.1) f <;> simp [closedCycleInjectionB,h]
  rw [hSum]
  refine (Finset.sum_le_sum (fun f _ => hQuery f)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hq
  have hcard := Fintype.card_le_of_injective
    (fun f : Fin L↪(V⊕Bool) => (f : Fin L→V⊕Bool))
    (fun f g h => Function.Embedding.ext (fun i=>congrFun h i))
  rw [Fintype.card_fun,Fintype.card_fin] at hcard
  exact_mod_cast hcard

noncomputable def ordinaryShortCycleBad {k : ℕ} (R : Finset ℕ) (B d : ℝ)
    (G : StaticParityGraphType V k) : Bool := by
  classical
  exact decide (∃ L∈R,B*d^L < ((simpleCycleTailRoster (fullNeighbors G.1) L).card:ℝ))

theorem trueOrdinaryShortCycle_bad_budget {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (R : Finset ℕ) (hR : ∀ L∈R,1≤L)
    (B d C : ℝ) (hB : 0<B) (hd : 0<d) (hC : 0≤C)
    (hQuery : ∀ L∈R, ∀ f : Fin L↪(V⊕Bool),
      weightedTest P (fun G => closedCycleInjectionB (fullNeighbors G.1) f) ≤
        C*(d/(Fintype.card (V⊕Bool):ℝ))^L) :
    weightedTest P (ordinaryShortCycleBad R B d)≤ (R.card:ℝ)*(C/B) := by
  classical
  have hN : 0<(Fintype.card (V⊕Bool):ℝ) := by simp [Fintype.card_sum]; positivity
  let tally (G : StaticParityGraphType V k) (L : ℕ) :=
    ((simpleCycleTailRoster (fullNeighbors G.1) L).card:ℝ)/(B*d^L)
  have hEach (L : ℕ) (hL : L∈R) : ∑ G,P G*tally G L≤C/B := by
    have hMom := trueOrdinaryCycle_upper_of_positive P hP L (hR L hL)
      (C*(d/(Fintype.card (V⊕Bool):ℝ))^L) (by positivity) (hQuery L hL)
    calc
      _ = (∑ G,P G*((simpleCycleTailRoster (fullNeighbors G.1) L).card:ℝ))/(B*d^L) := by
        simp only [tally,mul_div_assoc,Finset.sum_div]
      _ ≤ ((Fintype.card (V⊕Bool):ℝ)^L*(C*(d/(Fintype.card (V⊕Bool):ℝ))^L))/(B*d^L) :=
        div_le_div_of_nonneg_right hMom (by positivity)
      _ = _ := by rw [div_pow]; field_simp
  unfold weightedTest
  refine (Finset.sum_le_sum (g:=fun G=>P G*(∑ L∈R,tally G L)) ?_).trans ?_
  · intro G _
    by_cases hh : ordinaryShortCycleBad R B d G=true
    · obtain ⟨L,hL,hBad⟩ := of_decide_eq_true hh
      rw [ite_eq_left hh]
      calc
        P G = P G*1 := by ring
        _ ≤ P G*tally G L := mul_le_mul_of_nonneg_left ((one_le_div (by positivity)).mpr hBad.le) (hP G)
        _ ≤ P G*(∑ j∈R,tally G j) :=
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _=>by unfold tally; positivity) hL) (hP G)
    · rw [ite_eq_right hh]
      have ht : ∀ i∈R, 0≤tally G i := fun _ _=>by unfold tally; positivity
      exact mul_nonneg (hP G) (Finset.sum_nonneg ht)
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun L hL=>hEach L hL)).trans_eq (by simp [nsmul_eq_mul])

end JSP960.BookPrivateCavity.SameM

