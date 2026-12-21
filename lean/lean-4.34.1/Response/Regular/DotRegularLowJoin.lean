module

public import Response.Regular.DotRegularLowDensity
public import Response.Regular.DotRegularLowPorts
@[expose] public section

noncomputable section
open Finset Equiv
open scoped Classical
namespace Response.Regular.LowDegree
attribute [local irreducible] Finset.univ

abbrev CompatibleLayout {D n : ℕ} (a : Layout D n) :=
  {f : Pairing (Fin n × Fin D) // ∀ u, layoutColor a (f.val u) = layoutColor a u}

def redBluePairing {D n : ℕ} (a : Layout D n) (hD : 2 < D) :
    CompatibleLayout a ≃ Pairing (Fin n × Fin (D-2)) × Pairing (Fin n × Bool) :=
  (pairingFibre (layoutColor a)).trans ({
    toFun := fun f => (pairingMap (redSockets a hD).symm (f false),pairingMap (blueSockets a).symm (f true))
    invFun := fun p u => match u with
      | false => pairingMap (redSockets a hD) p.1
      | true => pairingMap (blueSockets a) p.2
    left_inv := fun f => by
      funext u
      cases u <;> exact Equiv.apply_symm_apply _ _
    right_inv := fun p => by
      apply Prod.ext
      · exact (pairingMap (redSockets a hD).symm).apply_symm_apply p.1
      · exact (pairingMap (blueSockets a).symm).apply_symm_apply p.2
  })

theorem redBlue_inverse_red {D n : ℕ} (a : Layout D n) (hD : 2 < D)
    (R : Pairing (Fin n × Fin (D-2))) (B : Pairing (Fin n × Bool)) (x : Fin n × Fin (D-2)) :
    ((redBluePairing a hD).symm (R,B)).val.val ((redSockets a hD x).val) =
      (redSockets a hD (R.val x)).val := by
  let e := redSockets a hD
  let f := (redBluePairing a hD).symm (R,B)
  have h := congrArg Prod.fst ((redBluePairing a hD).apply_symm_apply (R,B))
  change pairingMap e.symm (pairingFibre (layoutColor a) f false) = R at h
  have hh := congrArg (fun p : Pairing (Fin n × Fin (D-2)) => (e (p.val x)).val) h
  change (e (e.symm ((pairingFibre (layoutColor a) f false).val (e x)))).val =
    (e (R.val x)).val at hh
  rw [e.apply_symm_apply] at hh
  exact hh

theorem redBlue_inverse_blue {D n : ℕ} (a : Layout D n) (hD : 2 < D)
    (R : Pairing (Fin n × Fin (D-2))) (B : Pairing (Fin n × Bool)) (x : Fin n × Bool) :
    ((redBluePairing a hD).symm (R,B)).val.val ((blueSockets a x).val) =
      (blueSockets a (B.val x)).val := by
  let e := blueSockets a
  let f := (redBluePairing a hD).symm (R,B)
  have h := congrArg Prod.snd ((redBluePairing a hD).apply_symm_apply (R,B))
  change pairingMap e.symm (pairingFibre (layoutColor a) f true) = B at h
  have hh := congrArg (fun p : Pairing (Fin n × Bool) => (e (p.val x)).val) h
  change (e (e.symm ((pairingFibre (layoutColor a) f true).val (e x)))).val =
    (e (B.val x)).val at hh
  rw [e.apply_symm_apply] at hh
  exact hh


def joinedRaw {D n : ℕ} (a : Layout D n) (R : Pairing (Fin n × Fin (D-2)))
    (B : Pairing (Fin n × Bool)) (u : Fin n × Fin D) : Fin n × Fin D :=
  match layoutRowPorts a u.1 u.2 with
  | .inl i =>
    let y := R.val (u.1,i)
    (y.1,(layoutRowPorts a y.1).symm (.inl y.2))
  | .inr j =>
    let y := B.val (u.1,j)
    (y.1,(layoutRowPorts a y.1).symm (.inr y.2))

theorem redBlue_inverse_join {D n : ℕ} (a : Layout D n) (hD : 2 < D)
    (R : Pairing (Fin n × Fin (D-2))) (B : Pairing (Fin n × Bool)) :
    ((redBluePairing a hD).symm (R,B)).val.val = joinedRaw a R B := by
  funext u
  rcases u with ⟨v,j⟩
  unfold joinedRaw
  cases h : layoutRowPorts a v j with
  | inl i =>
    have h' := (layoutRowPorts a v).symm_apply_apply j
    rw [h] at h'
    have hR := redBlue_inverse_red a hD R B (v,i)
    change ((redBluePairing a hD).symm (R,B)).val.val
      (v,(layoutRowPorts a v).symm (.inl i)) = _ at hR
    rwa [h'] at hR
  | inr i =>
    have h' := (layoutRowPorts a v).symm_apply_apply j
    rw [h] at h'
    have hB := redBlue_inverse_blue a hD R B (v,i)
    change ((redBluePairing a hD).symm (R,B)).val.val
      (v,(layoutRowPorts a v).symm (.inr i)) = _ at hB
    rwa [h'] at hB

#print axioms redBlue_inverse_join
#print axioms redBluePairing
#print axioms redBlue_inverse_red
#print axioms redBlue_inverse_blue
end Response.Regular.LowDegree