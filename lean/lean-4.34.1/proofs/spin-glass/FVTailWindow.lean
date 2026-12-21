module

public import FVTailEvent
public import FVGibbsPlus
@[expose] public section

/-!
# Listing the bonds meeting a finite interval

Keep the first n exterior sites on each side. The resulting list contains
each interacting unordered pair exactly once. This lets the same deletion
argument handle internal and exterior spins.
-/

namespace FVTail
open Filter FVExterior SpinChain ChainBoundary FVGibbs
open InfiniteExterior (Ω naturalCut)
open scoped Topology
noncomputable section

variable {L n : ℕ} {z : ℤ}

abbrev Row (L n : ℕ) :=
  {e : Edge L // e.1 < e.2} ⊕ (Fin L × Fin n × Bool)

def address (z : ℤ) : Row L n → Key
  | .inl e => (z + e.val.1.val, z + e.val.2.val)
  | .inr (i,k,true) => (z - 1 - k.val, z + i.val)
  | .inr (i,k,false) => (z + i.val, z + L + k.val)

theorem address_inj (z : ℤ) : Function.Injective (address (L := L) (n := n) z) := by
  rintro (⟨⟨a,b⟩,h⟩|⟨i,k,_|_⟩) (⟨⟨a',b'⟩,h'⟩|⟨i',k',_|_⟩) e <;>
    simp [address, Fin.ext_iff] at e ⊢ <;> omega

theorem listed {a b : ℤ} (ha : z - n ≤ a) (hb : b < z + L + n) (hlt : a < b)
    (h : a ∈ Set.Ico z (z + L) ∨ b ∈ Set.Ico z (z + L)) :
    (a,b) ∈ Set.range (address (L := L) (n := n) z) := by
  simp only [Set.mem_Ico] at h
  rcases lt_or_ge a z with hl | hl
  · refine ⟨.inr (⟨(b-z).toNat,by omega⟩, ⟨(z-1-a).toNat,by omega⟩,true),?_⟩
    simp only [address, Prod.mk.injEq]
    omega
  rcases lt_or_ge b (z + L) with hr | hr
  · refine ⟨.inl ⟨(⟨(a-z).toNat,by omega⟩,⟨(b-z).toNat,by omega⟩),?_⟩,?_⟩
    · change (a-z).toNat < (b-z).toNat
      omega
    · simp only [address,Prod.mk.injEq]
      omega
  · refine ⟨.inr (⟨(a-z).toNat,by omega⟩,⟨(b-(z+L)).toNat,by omega⟩,false),?_⟩
    simp only [address, Prod.mk.injEq]
    omega

def kernel (β σ : ℝ) (s : Config) (e : Key) : ℝ :=
  β * ((e.2-e.1).natAbs : ℝ)^(-σ) * (spin s e.1 * spin s e.2)

def cut (z : ℤ) (β σ : ℝ) (ω : Ω) (x : Spin L) (n : ℕ) :=
  ∑ r : Row L n, kernel β σ (extend z x) (address z r) * ω (address z r)

def full (z : ℤ) (β σ : ℝ) (ω : Ω) (x : Spin L) :=
  β * energy false σ (project L z σ ω).1 x + β * charge 1 (project L z σ ω).2 x

theorem inside_spin (z : ℤ) (x : Spin L) (i : Fin L) :
    spin (extend z x) (z + i.val) = sign x i := by
  simp [spin_extend,SpinReweight.bit]

theorem outside_spin (z : ℤ) (x : Spin L) (i : ℤ) (hi : i < z ∨ z + L ≤ i) :
    spin (extend z x) i = 1 := by
  have h : extend z x i = true := by
    unfold extend
    split_ifs <;> first | rfl | omega
  simp [spin,h]

theorem cut_eq (z : ℤ) (β σ : ℝ) (ω : Ω) (x : Spin L) (n : ℕ) :
    cut z β σ ω x n = β * energy false σ (project L z σ ω).1 x +
      β * ∑ i : Fin L, naturalCut z σ i n ω * vec x i := by
  rw [cut,Fintype.sum_sum_type]
  congr 1
  · rw [energy, Finset.sum_subtype _ (p := fun e : Edge L => e.1 < e.2)
      (fun _ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hh : (z + e.val.2.val - (z + e.val.1.val)).natAbs =
        e.val.2.val - e.val.1.val := by
      have he := e.property
      omega
    simp only [address, kernel, inside_spin, hh, SpinChain.dist, Bool.false_eq_true,
      ↓reduceIte, project]
    ring
  · rw [Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type,naturalCut,← Fin.sum_univ_eq_sum_range,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hl : (z + i.val - (z-1-k.val)).natAbs = i.val+1+k.val := by omega
    have hr : (z + L + k.val - (z+i.val)).natAbs = L-i.val+k.val := by omega
    have ha := outside_spin z x (z-1-k.val) (.inl (by omega))
    have hb := outside_spin z x (z+L+k.val) (.inr (by omega))
    simp only [Fintype.sum_bool,address,kernel,inside_spin,hl,hr,ha,hb,vec]
    ring

theorem cut_limit (z : ℤ) (β σ : ℝ) (ω : Ω) (x : Spin L)
    (h : ∀ i : Fin L, Tendsto (fun n => naturalCut z σ i n ω) atTop
      (𝓝 ((project L z σ ω).2 i))) :
    Tendsto (cut z β σ ω x) atTop (𝓝 (full z β σ ω x)) := by
  have ht := tendsto_finsetSum Finset.univ (fun i _ => (h i).mul_const (vec x i))
  simp only [funext (cut_eq z β σ ω x), full, charge, Pi.one_apply, one_mul]
  exact (ht.const_mul β).const_add _

end
end FVTail
