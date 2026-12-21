module

public import Response.Regular.DotOutsideProgram
public import Response.Regular.DotOutsideSuffixDraw
@[expose] public section

/-! The actual averaged regular-query hybrid step. Every conditional draw is
from the live physical sockets of a uniform permutation. -/

open Finset Equiv Real Response.ER
noncomputable section
namespace Response.Regular.DotOuter

variable {N k : ℕ}

def readState (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble (Fin N) k) (e h : ℕ)
    (w : {i : Fin N // (i:ℕ)<2*e+h} → Fin N) : Ensemble (Fin N) k :=
  if available : ∃ σ : SocketPerm N, prefixFn (2*e+h) σ = w then
    stateOf available.choose hk a E e h else E

theorem readState_exact (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble (Fin N) k)
    (e h : ℕ) (σ : SocketPerm N) :
    readState hk a E e h (prefixFn (2*e+h) σ) = stateOf σ hk a E e h := by
  unfold readState
  split
  · rename_i g
    apply state_congr
    intro i hi
    exact congrFun g.choose_spec ⟨i,hi⟩
  · rename_i g
    exact (g ⟨σ,rfl⟩).elim

theorem scalar_survival (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble (Fin N) k)
    (m : ℕ) :
    survival m (advance (scalarTrial (Fin N) hk a a) E) =
      (Response.ER.q k a.val a.val)^(alpha m) * survival m E := by
  obtain ⟨Ω,fin,w,s,hw,_,he⟩ := E.rep
  let _ := fin
  have nn : 0 ≤ E.run survives := by
    rw [he]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (survives_mem _).1
  unfold survival
  rw [scalar_run,mul_rpow nn (q_pos hk a a).le,mul_comm]

def totalPay (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble (Fin N) k)
    (m e h : ℕ) : ℝ :=
  ∑ σ : SocketPerm N, killedPayoff σ hk a m E e h

theorem physical_hybrid_step (hk : 2 ≤ k) (a : UnitInterval) (ha : 0 < a.val)
    (E : Ensemble (Fin N) k) {m e h : ℕ} (fit : 2*e+h+2 ≤ N) :
    (totalPay hk a E m (e+1) h +
      (Response.ER.q k a.val a.val)^(alpha m)*totalPay hk a E m e h)/2 ≤
      (1 + 1/(2*a.val^(alpha m)*(((laterSlots N (2*e+h)).card:ℝ)-1))) *
        totalPay hk a E m e (h+1) := by
  let u : Fin N := ⟨2*e+h,by omega⟩
  let v : Fin N := ⟨2*e+h+1,by omega⟩
  let P := laterSlots N (2*e+h)
  let K := 1 + 1/(2*a.val^(alpha m)*((P.card:ℝ)-1))
  have hu : 2*e+h ≤ (u:ℕ) := le_rfl
  have hv : 2*e+h ≤ (v:ℕ) := by change 2*e+h ≤ 2*e+h+1; omega
  have huv : u ≠ v := by
    intro eq
    have hval := congrArg Fin.val eq
    change 2*e+h = 2*e+h+1 at hval
    omega
  have um : u ∈ P := by simp [P, laterSlots,hu]
  have vm : v ∈ P := by simp [P, laterSlots,hv]
  have hP : 1 < P.card := one_lt_card.mpr ⟨u,um,v,vm,huv⟩
  let ES (σ : SocketPerm N) := stateOf σ hk a E e h
  let ed (w : {i : Fin N // (i:ℕ)<2*e+h} → Fin N) (i j : Fin N) :=
    survival m (advance (edgeTrial k i j) (readState hk a E e h w))
  let si (w : {i : Fin N // (i:ℕ)<2*e+h} → Fin N) (i : Fin N) :=
    survival m (advance (unary hk i a) (readState hk a E e h w))
  have compare σ :=
    one_socket_test (P.map σ.toEmbedding) (by simpa using hP) hk m (ES σ) a ha
  have Eeq :
      ∑ σ : SocketPerm N, distinctDraw (P.map σ.toEmbedding)
        (fun i j => survival m (advance (edgeTrial k i j) (ES σ))) =
      totalPay hk a E m (e+1) h := by
    calc
      _ = ∑ σ : SocketPerm N, distinctDraw (P.map σ.toEmbedding) (ed (prefixFn (2*e+h) σ)) := by
        simp_rw [ed, readState_exact, ES]
      _ = ∑ σ : SocketPerm N, ed (prefixFn (2*e+h) σ) (σ u) (σ v) :=
        suffix_pair_sum ed u v hu hv huv
      _ = _ := by
        symm
        simpa only [totalPay,ed,readState_exact,u,v] using full_pair_average hk a m E fit
  have Ueq :
      ∑ σ : SocketPerm N, unaryDraw (P.map σ.toEmbedding) hk m (ES σ) a =
      totalPay hk a E m e (h+1) := by
    have hu' : 2*e+h < N := by omega
    calc
      _ = ∑ σ : SocketPerm N, (∑ i ∈ P.map σ.toEmbedding, si (prefixFn (2*e+h) σ) i)/(P.card:ℝ) := by
        simp_rw [unaryDraw,card_map,si,readState_exact,ES]
      _ = ∑ σ : SocketPerm N, si (prefixFn (2*e+h) σ) (σ u) := suffix_single_sum si u hu
      _ = _ := by
        unfold totalPay
        refine sum_congr rfl fun σ _ => ?_
        simp only [si,readState_exact,killedPayoff,ite_eq_left (show 2*e+(h+1)≤N by omega)]
        rw [state_append_unary σ hk a E hu']
  have Seq :
      ∑ σ : SocketPerm N, survival m (advance (scalarTrial (Fin N) hk a a) (ES σ)) =
       (Response.ER.q k a.val a.val)^(alpha m) * totalPay hk a E m e h := by
    simp only [scalar_survival,totalPay,mul_sum,killedPayoff,
      ite_eq_left (show 2*e+h≤N by omega),ES]
  have sumstep := sum_le_sum (s:=univ) (fun σ _ => compare σ)
  simp only [card_map,←sum_div,sum_add_distrib,←mul_sum] at sumstep
  rw [Eeq,Seq,Ueq] at sumstep
  exact sumstep

#print axioms physical_hybrid_step
end Response.Regular.DotOuter
