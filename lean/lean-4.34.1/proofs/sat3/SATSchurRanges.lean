module

public import SATNullSchurCertificate
public import SATMidSpectrum
@[expose] public section

/-! Compose independently checked node intervals, allowing different subdivision
depths per row. Coverage concerns the actual lists of dual prices. -/
namespace Response.SATSign.Middle
open SAT Set
open SATModel.Boundary (rate)
local notation "P" => SATModel.Boundary.prior

def CertifiedRange (rows : List SchurNullNodeRow) (three : Bool) (lo hi : ℕ) :=
  ∀ i : ℕ, lo ≤ i → i < hi →
    ∃ d n m, NullSchurNodeCheck d n m (rows.getD i ⟨0,0,[]⟩) three

variable {rows : List SchurNullNodeRow} {three : Bool} {lo mid hi i d n m : ℕ}

theorem singleton_range
    (h : NullSchurNodeCheck d n m (rows.getD i ⟨0,0,[]⟩) three) :
    CertifiedRange rows three i (i+1) := by
  intro j h₁ h₂
  have he : j = i := by omega
  subst j
  exact ⟨d,n,m,h⟩

theorem CertifiedRange.join (a : CertifiedRange rows three lo mid)
    (b : CertifiedRange rows three mid hi) : CertifiedRange rows three lo hi := by
  intro j jl jh
  rcases lt_or_ge j mid with h|h
  · exact a _ jl h
  · exact b _ h jh

theorem CertifiedRange.prices (h : CertifiedRange rows three 0 rows.length)
    (units : ∀ r ∈ rows, r.yUnits < 10^6) :
    ∀ r ∈ rows, ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
      nullSchurChartRead three r.q s x ≤ r.chartPrice s x := by
  intro r hr
  have hy := units r hr
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  obtain ⟨d,n,m,c⟩ := h j.val (Nat.zero_le _) j.isLt
  rw [List.getD_eq_getElem _ _ j.isLt] at c
  exact c.chart hy

theorem prices₂ (h : CertifiedRange nullSchurNodeRows2 false 0 51) : Prices₂ :=
  CertifiedRange.prices (rows := nullSchurNodeRows2) (three := false) h (by decide +kernel)

theorem prices₃ (h : CertifiedRange nullSchurNodeRows3 true 0 39) : Prices₃ :=
  CertifiedRange.prices (rows := nullSchurNodeRows3) (three := true) h (by decide +kernel)

theorem low_of_rows {ν : ChannelLaw}
    (a : CertifiedRange nullSchurNodeRows2 false 0 51)
    (b : CertifiedRange nullSchurNodeRows3 true 0 39)
    (hcal : Calibrated P ν) (hfix : ν = transform rate ν) (hM : mixed ν 2 0 ≤ 0.315) :
    score rate ν ≤ 0 := low_score (prices₂ a) (prices₃ b) hcal hfix hM

#print axioms low_of_rows
end Response.SATSign.Middle
