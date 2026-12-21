module

public import Response.SATSign.FaceMatrixBudget
@[expose] public section

namespace Response.SATSign
open Finset
variable {ι : Type*}

def blockLimbDot (s : Finset ι) (a b : ι → ℤ) : Fin 4 → ℤ
  | 0 => ∑ i∈s,signedLimbLo (a i) (2^19)*signedLimbLo (b i) (2^21)
  | 1 => ∑ i∈s,signedLimbHi (a i) (2^19)*signedLimbLo (b i) (2^21)
  | 2 => ∑ i∈s,signedLimbLo (a i) (2^19)*signedLimbHi (b i) (2^21)
  | 3 => ∑ i∈s,signedLimbHi (a i) (2^19)*signedLimbHi (b i) (2^21)

def blockLimbDiv : Fin 4 → ℤ
  | 0 => 2^42
  | 1 => 2^23
  | 2 => 2^21
  | 3 => 2^2

def floorMatrixBlock (s : Finset ι) (a b : ι → ℤ) : ℤ :=
  ∑ k,blockLimbDot s a b k/blockLimbDiv k

theorem blockLimbDot_exact (s : Finset ι) (a b : ι → ℤ) :
    (∑ k : Fin 4, (blockLimbDot s a b k:ℝ)/(blockLimbDiv k:ℝ))/(2:ℝ)^42 =
      ∑ i∈s,((a i:ℝ)/2^37)*((b i:ℝ)/2^47) := by
  rw [Fin.sum_univ_four]
  simp only [blockLimbDot,blockLimbDiv]
  push_cast
  simp_rw [div_eq_mul_inv,sum_mul,← sum_add_distrib]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  have H := signedLimb_product (a i) (b i) (2^19) (2^21)
  have HH : (a i:ℝ)*(b i:ℝ)=
      (signedLimbLo (a i) (2^19):ℝ)*(signedLimbLo (b i) (2^21):ℝ)+
      (2:ℝ)^19*((signedLimbHi (a i) (2^19):ℝ)*(signedLimbLo (b i) (2^21):ℝ))+
      (2:ℝ)^21*((signedLimbLo (a i) (2^19):ℝ)*(signedLimbHi (b i) (2^21):ℝ))+
      (2:ℝ)^19*(2:ℝ)^21*((signedLimbHi (a i) (2^19):ℝ)*(signedLimbHi (b i) (2^21):ℝ)) := by
    exact_mod_cast H
  norm_num at HH ⊢
  linear_combination -HH/((2:ℝ)^84)

theorem floorMatrixBlock_error (s : Finset ι) (a b : ι → ℤ) :
    |(floorMatrixBlock s a b:ℝ)/2^42-
      ∑ i∈s,((a i:ℝ)/2^37)*((b i:ℝ)/2^47)|≤4/(2:ℝ)^42 := by
  have H := floorBlocks_error (univ : Finset (Fin 4)) (blockLimbDot s a b) blockLimbDiv
    (fun k _=>by fin_cases k <;> norm_num [blockLimbDiv])
  rw [← blockLimbDot_exact s a b,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^42)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [floorMatrixBlock] using H

theorem floorMatrixBlocks_error {κ : Type*} (blocks : Finset κ) (S : κ → Finset ι)
    (a b : ι → ℤ) (h : blocks.card≤8) :
    |(∑ k∈blocks,(floorMatrixBlock (S k) a b:ℝ)/2^42)-
       (∑ k∈blocks,∑ i∈S k,((a i:ℝ)/2^37)*((b i:ℝ)/2^47))|≤32/(2:ℝ)^42 := by
  have H := groupedSum_error blocks
    (fun k=>∑ i∈S k,((a i:ℝ)/2^37)*((b i:ℝ)/2^47))
    (fun k=>(floorMatrixBlock (S k) a b:ℝ)/2^42)
    (fun k _=>floorMatrixBlock_error (S k) a b)
  have H' : (blocks.card:ℝ)≤8 := by exact_mod_cast h
  exact H.trans ((mul_le_mul_of_nonneg_right H' (by positivity)).trans (by norm_num))

theorem floorMatrixPartition_error {κ : Type*} [DecidableEq ι]
    (s : Finset ι) (blocks : Finset κ) (S : κ → Finset ι)
    (hcover : blocks.biUnion S=s)
    (hdis : ∀ k∈blocks,∀ l∈blocks,k≠l→Disjoint (S k) (S l))
    (hblocks : blocks.card≤8) (a b : ι → ℤ) :
    |((∑ k∈blocks,floorMatrixBlock (S k) a b:ℤ):ℝ)/2^42-
      ∑ i∈s,((a i:ℝ)/2^37)*((b i:ℝ)/2^47)|≤32/(2:ℝ)^42 := by
  have H := floorMatrixBlocks_error blocks S a b hblocks
  have hT (f : ι→ℝ) : (∑ k∈blocks,∑ i∈S k,f i)=∑ i∈s,f i := by
    rw [← hcover]
    exact (sum_biUnion hdis).symm
  rw [hT] at H
  rw [Int.cast_sum,div_eq_mul_inv,sum_mul]
  exact H

/-- From the eight signed integer limb batches to one literal matrix
entry. Validity of the block partition is an explicit finite hypothesis. -/
theorem matrix_rawBlocks_wide {κ : Type*} [DecidableEq ι]
    (s : Finset ι) (blocks : Finset κ) (S : κ → Finset ι)
    (hcover : blocks.biUnion S=s)
    (hdis : ∀ k∈blocks,∀ l∈blocks,k≠l→Disjoint (S k) (S l))
    (hblocks : blocks.card≤8) (hcard : s.card≤3844)
    (a b : ι → ℤ) (w x y : ι → ℝ)
    (hw : ∀ i∈s,0≤w i) (hM : ∑ i∈s,w i=1)
    (hX : ∀ i∈s,|(a i:ℝ)/2^37-x i|≤1/2^37+1/2^118)
    (hY : ∀ i∈s,|(b i:ℝ)/2^47-w i*y i|≤1/2^47+w i/2^118)
    (hP : ∀ i∈s,|(a i:ℝ)/2^37|≤142/100)
    (hQ : ∀ i∈s,|y i|≤52/10) :
    |((∑ k∈blocks,floorMatrixBlock (S k) a b:ℤ):ℝ)/2^42-(∑ i∈s,w i*x i*y i)|
      ≤1/10^10 := by
  have hR := floorMatrixPartition_error s blocks S hcover hdis hblocks a b
  exact matrixEntry_wide_raw s w x y (fun i=>(a i:ℝ)/2^37) (fun i=>(b i:ℝ)/2^47)
    hcard hw hM hX hY hP hQ hR

theorem matrix_groupBlocks_wide {κ : Type*} [DecidableEq ι]
    (s : Finset ι) (blocks : Finset κ) (S : κ → Finset ι)
    (hcover : blocks.biUnion S=s)
    (hdis : ∀ k∈blocks,∀ l∈blocks,k≠l→Disjoint (S k) (S l))
    (hblocks : blocks.card≤8) (hcard : s.card≤3844)
    (a b : ι → ℤ) (w x y : ι → ℝ)
    (hw : ∀ i∈s,0≤w i) (hM : ∑ i∈s,w i=1)
    (hX : ∀ i∈s,|(a i:ℝ)/2^37-x i|≤1/2^37+1/2^76)
    (hY : ∀ i∈s,|(b i:ℝ)/2^47-w i*y i|≤1/2^47+w i/2^76)
    (hP : ∀ i∈s,|(a i:ℝ)/2^37|≤100000000001/10^11)
    (hQ : ∀ i∈s,|y i|≤1) :
    |((∑ k∈blocks,floorMatrixBlock (S k) a b:ℤ):ℝ)/2^42-(∑ i∈s,w i*x i*y i)|
      ≤5/10^11 := by
  have hR := floorMatrixPartition_error s blocks S hcover hdis hblocks a b
  exact matrixEntry_wide_group s w x y (fun i=>(a i:ℝ)/2^37) (fun i=>(b i:ℝ)/2^47)
    hcard hw hM hX hY hP hQ hR

end Response.SATSign

