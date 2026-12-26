module

public import NorthButterfly
public import NorthProduction
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section
open Response.SATSign.Middle.NorthFinite.Pack
open Response.SATSign.Middle.NorthFinite.Pack.Batch
namespace NorthCert.Kernel
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option exponentiation.threshold 2400

def bin (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem bin_eq (n k : ℕ) : bin n k = n.choose k := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def series (c : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let p := series c n
    let v := c n
    (p.1 + (v <<< (640*n)),p.2 + v)

theorem series_eq (c : ℕ → ℕ) (n : ℕ) :
    series c n = (∑ i ∈ range n, c i * ((2:ℕ)^640)^i, ∑ i ∈ range n, c i) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    simp only [series,ih,Nat.shiftLeft_eq,pow_mul,sum_range_succ]

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && below f n

theorem below_iff {f : ℕ → Bool} {n : ℕ} :
    below f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    simp only [below,Bool.and_eq_true,ih]
    exact ⟨fun ⟨a,b⟩ i hi => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
      (fun e => e.symm ▸ a) (b i), fun g => ⟨g n (by omega),fun i h => g i (by omega)⟩⟩

def slowCoeff (d s r : ℕ) : ℕ × ℕ :=
  series (fun k => bin (s+d) (k+d) * bin r k) (s+1)

/-! Each of the 2,496 row checks used to expand the same binomial
coefficients. The finite ranges below have independently checked lookup
tables. Outside these ranges we retain the original formula. -/
section
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem more {f : ℕ → Bool} {n : ℕ} (h : f n = true) (hs : below f n = true) :
    below f (n+1) = true := by
  rw [below,h,hs]
  rfl

def leftRow0 : ℕ → ℕ × ℕ := north_coeff_row 2 0
def leftRow1 : ℕ → ℕ × ℕ := north_coeff_row 2 1
def leftRow2 : ℕ → ℕ × ℕ := north_coeff_row 2 2
def leftRow3 : ℕ → ℕ × ℕ := north_coeff_row 2 3
def leftRow4 : ℕ → ℕ × ℕ := north_coeff_row 2 4
def leftRow5 : ℕ → ℕ × ℕ := north_coeff_row 2 5
def leftRow6 : ℕ → ℕ × ℕ := north_coeff_row 2 6
def leftRow7 : ℕ → ℕ × ℕ := north_coeff_row 2 7
def leftRow8 : ℕ → ℕ × ℕ := north_coeff_row 2 8
def leftRow9 : ℕ → ℕ × ℕ := north_coeff_row 2 9
def leftRow10 : ℕ → ℕ × ℕ := north_coeff_row 2 10
def leftRow11 : ℕ → ℕ × ℕ := north_coeff_row 2 11
def leftRow12 : ℕ → ℕ × ℕ := north_coeff_row 2 12
def leftRow13 : ℕ → ℕ × ℕ := north_coeff_row 2 13
def leftRow14 : ℕ → ℕ × ℕ := north_coeff_row 2 14
def leftRow15 : ℕ → ℕ × ℕ := north_coeff_row 2 15
def leftRow16 : ℕ → ℕ × ℕ := north_coeff_row 2 16
def leftRow17 : ℕ → ℕ × ℕ := north_coeff_row 2 17
def leftRow18 : ℕ → ℕ × ℕ := north_coeff_row 2 18
def leftRow19 : ℕ → ℕ × ℕ := north_coeff_row 2 19
def leftRow20 : ℕ → ℕ × ℕ := north_coeff_row 2 20
def leftRow21 : ℕ → ℕ × ℕ := north_coeff_row 2 21
def leftRow22 : ℕ → ℕ × ℕ := north_coeff_row 2 22
def leftRow23 : ℕ → ℕ × ℕ := north_coeff_row 2 23
def leftRow24 : ℕ → ℕ × ℕ := north_coeff_row 2 24
def leftRow25 : ℕ → ℕ × ℕ := north_coeff_row 2 25
def leftRow26 : ℕ → ℕ × ℕ := north_coeff_row 2 26
def leftRow27 : ℕ → ℕ × ℕ := north_coeff_row 2 27
def leftRow28 : ℕ → ℕ × ℕ := north_coeff_row 2 28
def leftRow29 : ℕ → ℕ × ℕ := north_coeff_row 2 29
def leftRow30 : ℕ → ℕ × ℕ := north_coeff_row 2 30
def leftRow31 : ℕ → ℕ × ℕ := north_coeff_row 2 31
def leftRow32 : ℕ → ℕ × ℕ := north_coeff_row 2 32
def leftRow33 : ℕ → ℕ × ℕ := north_coeff_row 2 33
def leftRow34 : ℕ → ℕ × ℕ := north_coeff_row 2 34
def leftRow35 : ℕ → ℕ × ℕ := north_coeff_row 2 35
def leftRow36 : ℕ → ℕ × ℕ := north_coeff_row 2 36
def leftRow37 : ℕ → ℕ × ℕ := north_coeff_row 2 37
def leftRow38 : ℕ → ℕ × ℕ := north_coeff_row 2 38
def leftRow39 : ℕ → ℕ × ℕ := north_coeff_row 2 39
def leftRow40 : ℕ → ℕ × ℕ := north_coeff_row 2 40
def leftRow41 : ℕ → ℕ × ℕ := north_coeff_row 2 41
def leftRow42 : ℕ → ℕ × ℕ := north_coeff_row 2 42
def leftRow43 : ℕ → ℕ × ℕ := north_coeff_row 2 43
def leftRow44 : ℕ → ℕ × ℕ := north_coeff_row 2 44
def leftRow45 : ℕ → ℕ × ℕ := north_coeff_row 2 45
def leftRow46 : ℕ → ℕ × ℕ := north_coeff_row 2 46
def leftRow47 : ℕ → ℕ × ℕ := north_coeff_row 2 47
def leftRow48 : ℕ → ℕ × ℕ := north_coeff_row 2 48
def leftRow49 : ℕ → ℕ × ℕ := north_coeff_row 2 49
def leftRow50 : ℕ → ℕ × ℕ := north_coeff_row 2 50
def leftRow51 : ℕ → ℕ × ℕ := north_coeff_row 2 51
def leftRow52 : ℕ → ℕ × ℕ := north_coeff_row 2 52
def leftRow53 : ℕ → ℕ × ℕ := north_coeff_row 2 53
def leftRow54 : ℕ → ℕ × ℕ := north_coeff_row 2 54
def leftRow55 : ℕ → ℕ × ℕ := north_coeff_row 2 55
def leftRow56 : ℕ → ℕ × ℕ := north_coeff_row 2 56
def leftRow57 : ℕ → ℕ × ℕ := north_coeff_row 2 57
def leftRow58 : ℕ → ℕ × ℕ := north_coeff_row 2 58
def leftRow59 : ℕ → ℕ × ℕ := north_coeff_row 2 59
def leftRow60 : ℕ → ℕ × ℕ := north_coeff_row 2 60
def leftRow61 : ℕ → ℕ × ℕ := north_coeff_row 2 61
def leftRow62 : ℕ → ℕ × ℕ := north_coeff_row 2 62
def leftRow63 : ℕ → ℕ × ℕ := north_coeff_row 2 63
def leftRow64 : ℕ → ℕ × ℕ := north_coeff_row 2 64
def leftRow65 : ℕ → ℕ × ℕ := north_coeff_row 2 65
def leftRow66 : ℕ → ℕ × ℕ := north_coeff_row 2 66
def leftRow67 : ℕ → ℕ × ℕ := north_coeff_row 2 67
def leftRow68 : ℕ → ℕ × ℕ := north_coeff_row 2 68
def leftRow69 : ℕ → ℕ × ℕ := north_coeff_row 2 69
def leftRow70 : ℕ → ℕ × ℕ := north_coeff_row 2 70
def leftRow71 : ℕ → ℕ × ℕ := north_coeff_row 2 71
def leftRow72 : ℕ → ℕ × ℕ := north_coeff_row 2 72
def leftRow73 : ℕ → ℕ × ℕ := north_coeff_row 2 73
def leftRow74 : ℕ → ℕ × ℕ := north_coeff_row 2 74
def leftRow75 : ℕ → ℕ × ℕ := north_coeff_row 2 75
def leftRow76 : ℕ → ℕ × ℕ := north_coeff_row 2 76
def leftRow77 : ℕ → ℕ × ℕ := north_coeff_row 2 77
def leftRow78 : ℕ → ℕ × ℕ := north_coeff_row 2 78
def leftRow79 : ℕ → ℕ × ℕ := north_coeff_row 2 79
def leftRow80 : ℕ → ℕ × ℕ := north_coeff_row 2 80
def leftRow81 : ℕ → ℕ × ℕ := north_coeff_row 2 81
def leftRow82 : ℕ → ℕ × ℕ := north_coeff_row 2 82
def leftRow83 : ℕ → ℕ × ℕ := north_coeff_row 2 83
def leftRow84 : ℕ → ℕ × ℕ := north_coeff_row 2 84
def leftRow85 : ℕ → ℕ × ℕ := north_coeff_row 2 85
def leftRow86 : ℕ → ℕ × ℕ := north_coeff_row 2 86
def leftRow87 : ℕ → ℕ × ℕ := north_coeff_row 2 87
def leftRow88 : ℕ → ℕ × ℕ := north_coeff_row 2 88
def leftRow89 : ℕ → ℕ × ℕ := north_coeff_row 2 89
def leftRow90 : ℕ → ℕ × ℕ := north_coeff_row 2 90
def leftRow91 : ℕ → ℕ × ℕ := north_coeff_row 2 91
def leftRow92 : ℕ → ℕ × ℕ := north_coeff_row 2 92
def leftRow93 : ℕ → ℕ × ℕ := north_coeff_row 2 93
def leftRow94 : ℕ → ℕ × ℕ := north_coeff_row 2 94
def leftRow95 : ℕ → ℕ × ℕ := north_coeff_row 2 95

def leftValues (s : ℕ) : ℕ → ℕ × ℕ :=
  (bif Nat.ble 48 s then (bif Nat.ble 72 s then (bif Nat.ble 84 s then (bif Nat.ble 90 s then (bif Nat.ble 93 s then (bif Nat.ble 94 s then (bif Nat.ble 95 s then leftRow95 else leftRow94) else leftRow93) else (bif Nat.ble 91 s then (bif Nat.ble 92 s then leftRow92 else leftRow91) else leftRow90)) else (bif Nat.ble 87 s then (bif Nat.ble 88 s then (bif Nat.ble 89 s then leftRow89 else leftRow88) else leftRow87) else (bif Nat.ble 85 s then (bif Nat.ble 86 s then leftRow86 else leftRow85) else leftRow84))) else (bif Nat.ble 78 s then (bif Nat.ble 81 s then (bif Nat.ble 82 s then (bif Nat.ble 83 s then leftRow83 else leftRow82) else leftRow81) else (bif Nat.ble 79 s then (bif Nat.ble 80 s then leftRow80 else leftRow79) else leftRow78)) else (bif Nat.ble 75 s then (bif Nat.ble 76 s then (bif Nat.ble 77 s then leftRow77 else leftRow76) else leftRow75) else (bif Nat.ble 73 s then (bif Nat.ble 74 s then leftRow74 else leftRow73) else leftRow72)))) else (bif Nat.ble 60 s then (bif Nat.ble 66 s then (bif Nat.ble 69 s then (bif Nat.ble 70 s then (bif Nat.ble 71 s then leftRow71 else leftRow70) else leftRow69) else (bif Nat.ble 67 s then (bif Nat.ble 68 s then leftRow68 else leftRow67) else leftRow66)) else (bif Nat.ble 63 s then (bif Nat.ble 64 s then (bif Nat.ble 65 s then leftRow65 else leftRow64) else leftRow63) else (bif Nat.ble 61 s then (bif Nat.ble 62 s then leftRow62 else leftRow61) else leftRow60))) else (bif Nat.ble 54 s then (bif Nat.ble 57 s then (bif Nat.ble 58 s then (bif Nat.ble 59 s then leftRow59 else leftRow58) else leftRow57) else (bif Nat.ble 55 s then (bif Nat.ble 56 s then leftRow56 else leftRow55) else leftRow54)) else (bif Nat.ble 51 s then (bif Nat.ble 52 s then (bif Nat.ble 53 s then leftRow53 else leftRow52) else leftRow51) else (bif Nat.ble 49 s then (bif Nat.ble 50 s then leftRow50 else leftRow49) else leftRow48))))) else (bif Nat.ble 24 s then (bif Nat.ble 36 s then (bif Nat.ble 42 s then (bif Nat.ble 45 s then (bif Nat.ble 46 s then (bif Nat.ble 47 s then leftRow47 else leftRow46) else leftRow45) else (bif Nat.ble 43 s then (bif Nat.ble 44 s then leftRow44 else leftRow43) else leftRow42)) else (bif Nat.ble 39 s then (bif Nat.ble 40 s then (bif Nat.ble 41 s then leftRow41 else leftRow40) else leftRow39) else (bif Nat.ble 37 s then (bif Nat.ble 38 s then leftRow38 else leftRow37) else leftRow36))) else (bif Nat.ble 30 s then (bif Nat.ble 33 s then (bif Nat.ble 34 s then (bif Nat.ble 35 s then leftRow35 else leftRow34) else leftRow33) else (bif Nat.ble 31 s then (bif Nat.ble 32 s then leftRow32 else leftRow31) else leftRow30)) else (bif Nat.ble 27 s then (bif Nat.ble 28 s then (bif Nat.ble 29 s then leftRow29 else leftRow28) else leftRow27) else (bif Nat.ble 25 s then (bif Nat.ble 26 s then leftRow26 else leftRow25) else leftRow24)))) else (bif Nat.ble 12 s then (bif Nat.ble 18 s then (bif Nat.ble 21 s then (bif Nat.ble 22 s then (bif Nat.ble 23 s then leftRow23 else leftRow22) else leftRow21) else (bif Nat.ble 19 s then (bif Nat.ble 20 s then leftRow20 else leftRow19) else leftRow18)) else (bif Nat.ble 15 s then (bif Nat.ble 16 s then (bif Nat.ble 17 s then leftRow17 else leftRow16) else leftRow15) else (bif Nat.ble 13 s then (bif Nat.ble 14 s then leftRow14 else leftRow13) else leftRow12))) else (bif Nat.ble 6 s then (bif Nat.ble 9 s then (bif Nat.ble 10 s then (bif Nat.ble 11 s then leftRow11 else leftRow10) else leftRow9) else (bif Nat.ble 7 s then (bif Nat.ble 8 s then leftRow8 else leftRow7) else leftRow6)) else (bif Nat.ble 3 s then (bif Nat.ble 4 s then (bif Nat.ble 5 s then leftRow5 else leftRow4) else leftRow3) else (bif Nat.ble 1 s then (bif Nat.ble 2 s then leftRow2 else leftRow1) else leftRow0))))))

private def leftOK (s : ℕ) :=
  below (fun r => leftValues s r == slowCoeff 2 s r) (s+1)

private theorem leftCheck0 : leftOK 0 = true := by decide +kernel
private theorem leftCheck1 : leftOK 1 = true := by decide +kernel
private theorem leftCheck2 : leftOK 2 = true := by decide +kernel
private theorem leftCheck3 : leftOK 3 = true := by decide +kernel
private theorem leftCheck4 : leftOK 4 = true := by decide +kernel
private theorem leftCheck5 : leftOK 5 = true := by decide +kernel
private theorem leftCheck6 : leftOK 6 = true := by decide +kernel
private theorem leftCheck7 : leftOK 7 = true := by decide +kernel
private theorem leftCheck8 : leftOK 8 = true := by decide +kernel
private theorem leftCheck9 : leftOK 9 = true := by decide +kernel
private theorem leftCheck10 : leftOK 10 = true := by decide +kernel
private theorem leftCheck11 : leftOK 11 = true := by decide +kernel
private theorem leftCheck12 : leftOK 12 = true := by decide +kernel
private theorem leftCheck13 : leftOK 13 = true := by decide +kernel
private theorem leftCheck14 : leftOK 14 = true := by decide +kernel
private theorem leftCheck15 : leftOK 15 = true := by decide +kernel
private theorem leftCheck16 : leftOK 16 = true := by decide +kernel
private theorem leftCheck17 : leftOK 17 = true := by decide +kernel
private theorem leftCheck18 : leftOK 18 = true := by decide +kernel
private theorem leftCheck19 : leftOK 19 = true := by decide +kernel
private theorem leftCheck20 : leftOK 20 = true := by decide +kernel
private theorem leftCheck21 : leftOK 21 = true := by decide +kernel
private theorem leftCheck22 : leftOK 22 = true := by decide +kernel
private theorem leftCheck23 : leftOK 23 = true := by decide +kernel
private theorem leftCheck24 : leftOK 24 = true := by decide +kernel
private theorem leftCheck25 : leftOK 25 = true := by decide +kernel
private theorem leftCheck26 : leftOK 26 = true := by decide +kernel
private theorem leftCheck27 : leftOK 27 = true := by decide +kernel
private theorem leftCheck28 : leftOK 28 = true := by decide +kernel
private theorem leftCheck29 : leftOK 29 = true := by decide +kernel
private theorem leftCheck30 : leftOK 30 = true := by decide +kernel
private theorem leftCheck31 : leftOK 31 = true := by decide +kernel
private theorem leftCheck32 : leftOK 32 = true := by decide +kernel
private theorem leftCheck33 : leftOK 33 = true := by decide +kernel
private theorem leftCheck34 : leftOK 34 = true := by decide +kernel
private theorem leftCheck35 : leftOK 35 = true := by decide +kernel
private theorem leftCheck36 : leftOK 36 = true := by decide +kernel
private theorem leftCheck37 : leftOK 37 = true := by decide +kernel
private theorem leftCheck38 : leftOK 38 = true := by decide +kernel
private theorem leftCheck39 : leftOK 39 = true := by decide +kernel
private theorem leftCheck40 : leftOK 40 = true := by decide +kernel
private theorem leftCheck41 : leftOK 41 = true := by decide +kernel
private theorem leftCheck42 : leftOK 42 = true := by decide +kernel
private theorem leftCheck43 : leftOK 43 = true := by decide +kernel
private theorem leftCheck44 : leftOK 44 = true := by decide +kernel
private theorem leftCheck45 : leftOK 45 = true := by decide +kernel
private theorem leftCheck46 : leftOK 46 = true := by decide +kernel
private theorem leftCheck47 : leftOK 47 = true := by decide +kernel
private theorem leftCheck48 : leftOK 48 = true := by decide +kernel
private theorem leftCheck49 : leftOK 49 = true := by decide +kernel
private theorem leftCheck50 : leftOK 50 = true := by decide +kernel
private theorem leftCheck51 : leftOK 51 = true := by decide +kernel
private theorem leftCheck52 : leftOK 52 = true := by decide +kernel
private theorem leftCheck53 : leftOK 53 = true := by decide +kernel
private theorem leftCheck54 : leftOK 54 = true := by decide +kernel
private theorem leftCheck55 : leftOK 55 = true := by decide +kernel
private theorem leftCheck56 : leftOK 56 = true := by decide +kernel
private theorem leftCheck57 : leftOK 57 = true := by decide +kernel
private theorem leftCheck58 : leftOK 58 = true := by decide +kernel
private theorem leftCheck59 : leftOK 59 = true := by decide +kernel
private theorem leftCheck60 : leftOK 60 = true := by decide +kernel
private theorem leftCheck61 : leftOK 61 = true := by decide +kernel
private theorem leftCheck62 : leftOK 62 = true := by decide +kernel
private theorem leftCheck63 : leftOK 63 = true := by decide +kernel
private theorem leftCheck64 : leftOK 64 = true := by decide +kernel
private theorem leftCheck65 : leftOK 65 = true := by decide +kernel
private theorem leftCheck66 : leftOK 66 = true := by decide +kernel
private theorem leftCheck67 : leftOK 67 = true := by decide +kernel
private theorem leftCheck68 : leftOK 68 = true := by decide +kernel
private theorem leftCheck69 : leftOK 69 = true := by decide +kernel
private theorem leftCheck70 : leftOK 70 = true := by decide +kernel
private theorem leftCheck71 : leftOK 71 = true := by decide +kernel
private theorem leftCheck72 : leftOK 72 = true := by decide +kernel
private theorem leftCheck73 : leftOK 73 = true := by decide +kernel
private theorem leftCheck74 : leftOK 74 = true := by decide +kernel
private theorem leftCheck75 : leftOK 75 = true := by decide +kernel
private theorem leftCheck76 : leftOK 76 = true := by decide +kernel
private theorem leftCheck77 : leftOK 77 = true := by decide +kernel
private theorem leftCheck78 : leftOK 78 = true := by decide +kernel
private theorem leftCheck79 : leftOK 79 = true := by decide +kernel
private theorem leftCheck80 : leftOK 80 = true := by decide +kernel
private theorem leftCheck81 : leftOK 81 = true := by decide +kernel
private theorem leftCheck82 : leftOK 82 = true := by decide +kernel
private theorem leftCheck83 : leftOK 83 = true := by decide +kernel
private theorem leftCheck84 : leftOK 84 = true := by decide +kernel
private theorem leftCheck85 : leftOK 85 = true := by decide +kernel
private theorem leftCheck86 : leftOK 86 = true := by decide +kernel
private theorem leftCheck87 : leftOK 87 = true := by decide +kernel
private theorem leftCheck88 : leftOK 88 = true := by decide +kernel
private theorem leftCheck89 : leftOK 89 = true := by decide +kernel
private theorem leftCheck90 : leftOK 90 = true := by decide +kernel
private theorem leftCheck91 : leftOK 91 = true := by decide +kernel
private theorem leftCheck92 : leftOK 92 = true := by decide +kernel
private theorem leftCheck93 : leftOK 93 = true := by decide +kernel
private theorem leftCheck94 : leftOK 94 = true := by decide +kernel
private theorem leftCheck95 : leftOK 95 = true := by decide +kernel

private theorem leftValid : below leftOK 96 = true :=
  (more (f:=leftOK) (n:=95) leftCheck95 (more (f:=leftOK) (n:=94) leftCheck94 (more (f:=leftOK) (n:=93) leftCheck93 (more (f:=leftOK) (n:=92) leftCheck92 (more (f:=leftOK) (n:=91) leftCheck91 (more (f:=leftOK) (n:=90) leftCheck90 (more (f:=leftOK) (n:=89) leftCheck89 (more (f:=leftOK) (n:=88) leftCheck88 (more (f:=leftOK) (n:=87) leftCheck87 (more (f:=leftOK) (n:=86) leftCheck86 (more (f:=leftOK) (n:=85) leftCheck85 (more (f:=leftOK) (n:=84) leftCheck84 (more (f:=leftOK) (n:=83) leftCheck83 (more (f:=leftOK) (n:=82) leftCheck82 (more (f:=leftOK) (n:=81) leftCheck81 (more (f:=leftOK) (n:=80) leftCheck80 (more (f:=leftOK) (n:=79) leftCheck79 (more (f:=leftOK) (n:=78) leftCheck78 (more (f:=leftOK) (n:=77) leftCheck77 (more (f:=leftOK) (n:=76) leftCheck76 (more (f:=leftOK) (n:=75) leftCheck75 (more (f:=leftOK) (n:=74) leftCheck74 (more (f:=leftOK) (n:=73) leftCheck73 (more (f:=leftOK) (n:=72) leftCheck72 (more (f:=leftOK) (n:=71) leftCheck71 (more (f:=leftOK) (n:=70) leftCheck70 (more (f:=leftOK) (n:=69) leftCheck69 (more (f:=leftOK) (n:=68) leftCheck68 (more (f:=leftOK) (n:=67) leftCheck67 (more (f:=leftOK) (n:=66) leftCheck66 (more (f:=leftOK) (n:=65) leftCheck65 (more (f:=leftOK) (n:=64) leftCheck64 (more (f:=leftOK) (n:=63) leftCheck63 (more (f:=leftOK) (n:=62) leftCheck62 (more (f:=leftOK) (n:=61) leftCheck61 (more (f:=leftOK) (n:=60) leftCheck60 (more (f:=leftOK) (n:=59) leftCheck59 (more (f:=leftOK) (n:=58) leftCheck58 (more (f:=leftOK) (n:=57) leftCheck57 (more (f:=leftOK) (n:=56) leftCheck56 (more (f:=leftOK) (n:=55) leftCheck55 (more (f:=leftOK) (n:=54) leftCheck54 (more (f:=leftOK) (n:=53) leftCheck53 (more (f:=leftOK) (n:=52) leftCheck52 (more (f:=leftOK) (n:=51) leftCheck51 (more (f:=leftOK) (n:=50) leftCheck50 (more (f:=leftOK) (n:=49) leftCheck49 (more (f:=leftOK) (n:=48) leftCheck48 (more (f:=leftOK) (n:=47) leftCheck47 (more (f:=leftOK) (n:=46) leftCheck46 (more (f:=leftOK) (n:=45) leftCheck45 (more (f:=leftOK) (n:=44) leftCheck44 (more (f:=leftOK) (n:=43) leftCheck43 (more (f:=leftOK) (n:=42) leftCheck42 (more (f:=leftOK) (n:=41) leftCheck41 (more (f:=leftOK) (n:=40) leftCheck40 (more (f:=leftOK) (n:=39) leftCheck39 (more (f:=leftOK) (n:=38) leftCheck38 (more (f:=leftOK) (n:=37) leftCheck37 (more (f:=leftOK) (n:=36) leftCheck36 (more (f:=leftOK) (n:=35) leftCheck35 (more (f:=leftOK) (n:=34) leftCheck34 (more (f:=leftOK) (n:=33) leftCheck33 (more (f:=leftOK) (n:=32) leftCheck32 (more (f:=leftOK) (n:=31) leftCheck31 (more (f:=leftOK) (n:=30) leftCheck30 (more (f:=leftOK) (n:=29) leftCheck29 (more (f:=leftOK) (n:=28) leftCheck28 (more (f:=leftOK) (n:=27) leftCheck27 (more (f:=leftOK) (n:=26) leftCheck26 (more (f:=leftOK) (n:=25) leftCheck25 (more (f:=leftOK) (n:=24) leftCheck24 (more (f:=leftOK) (n:=23) leftCheck23 (more (f:=leftOK) (n:=22) leftCheck22 (more (f:=leftOK) (n:=21) leftCheck21 (more (f:=leftOK) (n:=20) leftCheck20 (more (f:=leftOK) (n:=19) leftCheck19 (more (f:=leftOK) (n:=18) leftCheck18 (more (f:=leftOK) (n:=17) leftCheck17 (more (f:=leftOK) (n:=16) leftCheck16 (more (f:=leftOK) (n:=15) leftCheck15 (more (f:=leftOK) (n:=14) leftCheck14 (more (f:=leftOK) (n:=13) leftCheck13 (more (f:=leftOK) (n:=12) leftCheck12 (more (f:=leftOK) (n:=11) leftCheck11 (more (f:=leftOK) (n:=10) leftCheck10 (more (f:=leftOK) (n:=9) leftCheck9 (more (f:=leftOK) (n:=8) leftCheck8 (more (f:=leftOK) (n:=7) leftCheck7 (more (f:=leftOK) (n:=6) leftCheck6 (more (f:=leftOK) (n:=5) leftCheck5 (more (f:=leftOK) (n:=4) leftCheck4 (more (f:=leftOK) (n:=3) leftCheck3 (more (f:=leftOK) (n:=2) leftCheck2 (more (f:=leftOK) (n:=1) leftCheck1 (more (f:=leftOK) (n:=0) leftCheck0 rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def rightRow0 : ℕ → ℕ × ℕ := north_coeff_row 0 0
def rightRow1 : ℕ → ℕ × ℕ := north_coeff_row 0 1
def rightRow2 : ℕ → ℕ × ℕ := north_coeff_row 0 2
def rightRow3 : ℕ → ℕ × ℕ := north_coeff_row 0 3
def rightRow4 : ℕ → ℕ × ℕ := north_coeff_row 0 4
def rightRow5 : ℕ → ℕ × ℕ := north_coeff_row 0 5
def rightRow6 : ℕ → ℕ × ℕ := north_coeff_row 0 6
def rightRow7 : ℕ → ℕ × ℕ := north_coeff_row 0 7
def rightRow8 : ℕ → ℕ × ℕ := north_coeff_row 0 8
def rightRow9 : ℕ → ℕ × ℕ := north_coeff_row 0 9
def rightRow10 : ℕ → ℕ × ℕ := north_coeff_row 0 10
def rightRow11 : ℕ → ℕ × ℕ := north_coeff_row 0 11
def rightRow12 : ℕ → ℕ × ℕ := north_coeff_row 0 12
def rightRow13 : ℕ → ℕ × ℕ := north_coeff_row 0 13
def rightRow14 : ℕ → ℕ × ℕ := north_coeff_row 0 14
def rightRow15 : ℕ → ℕ × ℕ := north_coeff_row 0 15
def rightRow16 : ℕ → ℕ × ℕ := north_coeff_row 0 16
def rightRow17 : ℕ → ℕ × ℕ := north_coeff_row 0 17
def rightRow18 : ℕ → ℕ × ℕ := north_coeff_row 0 18
def rightRow19 : ℕ → ℕ × ℕ := north_coeff_row 0 19
def rightRow20 : ℕ → ℕ × ℕ := north_coeff_row 0 20
def rightRow21 : ℕ → ℕ × ℕ := north_coeff_row 0 21
def rightRow22 : ℕ → ℕ × ℕ := north_coeff_row 0 22
def rightRow23 : ℕ → ℕ × ℕ := north_coeff_row 0 23
def rightRow24 : ℕ → ℕ × ℕ := north_coeff_row 0 24
def rightRow25 : ℕ → ℕ × ℕ := north_coeff_row 0 25

def rightValues (s : ℕ) : ℕ → ℕ × ℕ :=
  (bif Nat.ble 13 s then (bif Nat.ble 19 s then (bif Nat.ble 22 s then (bif Nat.ble 24 s then (bif Nat.ble 25 s then rightRow25 else rightRow24) else (bif Nat.ble 23 s then rightRow23 else rightRow22)) else (bif Nat.ble 20 s then (bif Nat.ble 21 s then rightRow21 else rightRow20) else rightRow19)) else (bif Nat.ble 16 s then (bif Nat.ble 17 s then (bif Nat.ble 18 s then rightRow18 else rightRow17) else rightRow16) else (bif Nat.ble 14 s then (bif Nat.ble 15 s then rightRow15 else rightRow14) else rightRow13))) else (bif Nat.ble 6 s then (bif Nat.ble 9 s then (bif Nat.ble 11 s then (bif Nat.ble 12 s then rightRow12 else rightRow11) else (bif Nat.ble 10 s then rightRow10 else rightRow9)) else (bif Nat.ble 7 s then (bif Nat.ble 8 s then rightRow8 else rightRow7) else rightRow6)) else (bif Nat.ble 3 s then (bif Nat.ble 4 s then (bif Nat.ble 5 s then rightRow5 else rightRow4) else rightRow3) else (bif Nat.ble 1 s then (bif Nat.ble 2 s then rightRow2 else rightRow1) else rightRow0))))

private def rightOK (s : ℕ) :=
  below (fun r => rightValues s r == slowCoeff 0 s r) 26

private theorem rightCheck0 : rightOK 0 = true := by decide +kernel
private theorem rightCheck1 : rightOK 1 = true := by decide +kernel
private theorem rightCheck2 : rightOK 2 = true := by decide +kernel
private theorem rightCheck3 : rightOK 3 = true := by decide +kernel
private theorem rightCheck4 : rightOK 4 = true := by decide +kernel
private theorem rightCheck5 : rightOK 5 = true := by decide +kernel
private theorem rightCheck6 : rightOK 6 = true := by decide +kernel
private theorem rightCheck7 : rightOK 7 = true := by decide +kernel
private theorem rightCheck8 : rightOK 8 = true := by decide +kernel
private theorem rightCheck9 : rightOK 9 = true := by decide +kernel
private theorem rightCheck10 : rightOK 10 = true := by decide +kernel
private theorem rightCheck11 : rightOK 11 = true := by decide +kernel
private theorem rightCheck12 : rightOK 12 = true := by decide +kernel
private theorem rightCheck13 : rightOK 13 = true := by decide +kernel
private theorem rightCheck14 : rightOK 14 = true := by decide +kernel
private theorem rightCheck15 : rightOK 15 = true := by decide +kernel
private theorem rightCheck16 : rightOK 16 = true := by decide +kernel
private theorem rightCheck17 : rightOK 17 = true := by decide +kernel
private theorem rightCheck18 : rightOK 18 = true := by decide +kernel
private theorem rightCheck19 : rightOK 19 = true := by decide +kernel
private theorem rightCheck20 : rightOK 20 = true := by decide +kernel
private theorem rightCheck21 : rightOK 21 = true := by decide +kernel
private theorem rightCheck22 : rightOK 22 = true := by decide +kernel
private theorem rightCheck23 : rightOK 23 = true := by decide +kernel
private theorem rightCheck24 : rightOK 24 = true := by decide +kernel
private theorem rightCheck25 : rightOK 25 = true := by decide +kernel

private theorem rightValid : below rightOK 26 = true :=
  (more (f:=rightOK) (n:=25) rightCheck25 (more (f:=rightOK) (n:=24) rightCheck24 (more (f:=rightOK) (n:=23) rightCheck23 (more (f:=rightOK) (n:=22) rightCheck22 (more (f:=rightOK) (n:=21) rightCheck21 (more (f:=rightOK) (n:=20) rightCheck20 (more (f:=rightOK) (n:=19) rightCheck19 (more (f:=rightOK) (n:=18) rightCheck18 (more (f:=rightOK) (n:=17) rightCheck17 (more (f:=rightOK) (n:=16) rightCheck16 (more (f:=rightOK) (n:=15) rightCheck15 (more (f:=rightOK) (n:=14) rightCheck14 (more (f:=rightOK) (n:=13) rightCheck13 (more (f:=rightOK) (n:=12) rightCheck12 (more (f:=rightOK) (n:=11) rightCheck11 (more (f:=rightOK) (n:=10) rightCheck10 (more (f:=rightOK) (n:=9) rightCheck9 (more (f:=rightOK) (n:=8) rightCheck8 (more (f:=rightOK) (n:=7) rightCheck7 (more (f:=rightOK) (n:=6) rightCheck6 (more (f:=rightOK) (n:=5) rightCheck5 (more (f:=rightOK) (n:=4) rightCheck4 (more (f:=rightOK) (n:=3) rightCheck3 (more (f:=rightOK) (n:=2) rightCheck2 (more (f:=rightOK) (n:=1) rightCheck1 (more (f:=rightOK) (n:=0) rightCheck0 rfl))))))))))))))))))))))))))

end

def coeff (d s r : ℕ) : ℕ × ℕ :=
  if d = 2 ∧ s < 96 ∧ r ≤ s then leftValues s r
  else if d = 0 ∧ s < 26 ∧ r < 26 then rightValues s r
  else slowCoeff d s r

private theorem coeff_correct (d s r : ℕ) : coeff d s r = slowCoeff d s r := by
  unfold coeff
  split
  · rename_i h
    obtain ⟨rfl,hs,hr⟩ := h
    have h := below_iff.mp leftValid s hs
    unfold leftOK at h
    exact eq_of_beq (below_iff.mp h r (by omega))
  · split
    · rename_i h
      obtain ⟨rfl,hs,hr⟩ := h
      have h := below_iff.mp rightValid s hs
      unfold rightOK at h
      exact eq_of_beq (below_iff.mp h r hr)
    · rfl

theorem coeff_eq (d s r : ℕ) :
    coeff d s r = (forward (2^640) (fun i : Fin (s+1) =>
      (s+d).choose (i.val+d) * r.choose i.val),
      ∑ i : Fin (s+1), (s+d).choose (i.val+d) * r.choose i.val) := by
  rw [coeff_correct]
  simp only [slowCoeff,series_eq,bin_eq,forward,← Fin.sum_univ_eq_sum_range]

def chunk (z r : ℕ) := (z >>> (64*(26*r))) % 2^(64*26)

def target (z r l : ℕ) : ℤ := signedVal ((chunk z r >>> (64*l)) % 2^64)

theorem target_eq (z r l : ℕ) (h : l < 26) :
    target z r l = signedRow z (26*r+l) := by
  have hh := Sym.extract (z >>> (64*(26*r))) 0 l 26 h
  rw [Nat.zero_shiftLeft,add_zero,Sym.pick_lower,add_comm l] at hh
  unfold target signedRow chunk
  rw [←hh,pick,←binary_read_eq_digit]
  rfl

def allRows (f : ℕ → ℕ → Bool) (k : ℕ) : List ℕ → Bool
  | [] => true
  | z::zs => f k z && allRows f (k+1) zs

theorem allRows_append {f : ℕ → ℕ → Bool} {xs ys : List ℕ} {k l : ℕ}
    (a : allRows f k xs) (b : allRows f l ys) (h : k+xs.length=l) :
    allRows f k (xs++ys) := by
  induction xs generalizing k with
  | nil => simp only [List.length_nil,Nat.add_zero] at h; exact h.symm ▸ b
  | cons x xs ih =>
    simp only [allRows,Bool.and_eq_true,List.cons_append] at a ⊢
    simp only [List.length_cons] at h
    exact ⟨a.1,ih a.2 (by omega)⟩

theorem allRows_get {f : ℕ → ℕ → Bool} {xs : List ℕ} {k : ℕ} (h : allRows f k xs)
    (i : ℕ) (hi : i<xs.length) : f (k+i) xs[i] := by
  induction xs generalizing k i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [allRows,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ j =>
      have hh := ih h.2 j (Nat.lt_of_succ_lt_succ hi)
      rw [show k+j.succ=k+1+j by omega,List.getElem_cons_succ]
      exact hh
end NorthCert.Kernel
