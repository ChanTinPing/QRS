module

public import CriticalQueryMixedGenealogySum
public import CriticalQueryForcedRootLedger
public import CriticalQueryPredictableRareStop
@[expose] public section

/-!
# Combined rare-cost scaling at the critical population
The three terms are forced-root pairs, near live endpoint pairs, and
far triples with an actual long private arm. The geometric ledger makes
the latter J L^4 + J^2 L^3. All probability still refers to the true
capped FIFO experiment, with an upper comparison on fixed certificates.
-/
namespace JSP960.CriticalQuery.TripleGenealogy
noncomputable section

theorem scaled_rare_budget (R A H J L B d M F U W : ℝ)
    (hR : 0<R) (hA : 0≤A) (hJ : 0≤J) (hL : 0≤L)
    (hB : 0≤B) (hd : 0≤d) (hM : 0≤M) (hF : 0≤F) (hU : 0≤U) (hW : 0≤W)
    (hrJ : J≤A*R) (hrL : L≤H*R) :
    (M/R^3)*(F*J+U*B*J*L+W*(d/R^3)*B*(J*L^4+J^2*L^3)) ≤
      M*F*A/R^2+(M*U*B*A*H+M*W*d*B*(A*H^4+A^2*H^3))/R := by
  calc
    _ ≤ (M/R^3)*(F*(A*R)+U*B*(A*R)*(H*R)+
        W*(d/R^3)*B*((A*R)*(H*R)^4+(A*R)^2*(H*R)^3)) := by gcongr
    _ = _ := by field_simp [hR.ne']; ring

theorem adaptive_root_payment_constant (J : ℕ) (Q N A R D : ℝ) (hR : 0<R)
    (hN : 0<N) (hQ : 0≤Q) (hhalf : Q≤N/2) (hA : 0≤A)
    (hJ : (J:ℝ)≤A*R) (hQD : Q/N≤D/R) :
    (N/(N-Q))^J ≤ Real.exp (2*A*D) := by
  apply (Predictable.aggregate_root_density_bound N Q J hN hQ hhalf).trans
  apply Real.exp_le_exp.mpr
  calc
    2*(J:ℝ)*Q/N = 2*(J:ℝ)*(Q/N) := by ring
    _ ≤ 2*(A*R)*(D/R) := by gcongr
    _ = _ := by field_simp [hR.ne']; ring

#print axioms scaled_rare_budget
#print axioms adaptive_root_payment_constant
end
end JSP960.CriticalQuery.TripleGenealogy
