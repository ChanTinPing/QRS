module

public import SATDotRayPieces
public import SATDotNorthMinusActual
public import SATDotRayP0
public import SATDotRayN
public import SATDotRayBase0
public import SATDotRayBase2
public import SATDotRayBase4
public import SATDotRayBase6
public import SATDotRayBase8
public import SATDotRayBase10
public import SATDotRayBase12
public import SATDotRayBase14
public import SATDotRayBase16
public import SATDotRayBase18
public import SATDotRayBase20
public import SATDotRayBase22
public import SATDotRayBase24
public import SATDotRayBase26
public import SATDotRayBase28
public import SATDotRayBase30
public import SATDotRayBase32
public import SATDotRayBase34
public import SATDotRayBase36
public import SATDotRayBase38
public import SATDotRayBase40
public import SATDotRayBase42
public import SATDotRayBase44
public import SATDotRayBase46
public import SATDotRayBase48
public import SATDotRayBase50
public import SATDotRayBase52
public import SATDotRayBase54
public import SATDotRayBase56
public import SATDotRayBase58
public import SATDotRayBase60
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
open Arms
def groups : Parts := [(Base0.inputs, Base0.table), (Base2.inputs, Base2.table), (Base4.inputs, Base4.table), (Base6.inputs, Base6.table), (Base8.inputs, Base8.table), (Base10.inputs, Base10.table), (Base12.inputs, Base12.table), (Base14.inputs, Base14.table), (Base16.inputs, Base16.table), (Base18.inputs, Base18.table), (Base20.inputs, Base20.table), (Base22.inputs, Base22.table), (Base24.inputs, Base24.table), (Base26.inputs, Base26.table), (Base28.inputs, Base28.table), (Base30.inputs, Base30.table), (Base32.inputs, Base32.table), (Base34.inputs, Base34.table), (Base36.inputs, Base36.table), (Base38.inputs, Base38.table), (Base40.inputs, Base40.table), (Base42.inputs, Base42.table), (Base44.inputs, Base44.table), (Base46.inputs, Base46.table), (Base48.inputs, Base48.table), (Base50.inputs, Base50.table), (Base52.inputs, Base52.table), (Base54.inputs, Base54.table), (Base56.inputs, Base56.table), (Base58.inputs, Base58.table), (Base60.inputs, Base60.table)]
theorem verified : ValidParts groups :=
  ValidParts.more Base0.held (ValidParts.more Base2.held (ValidParts.more Base4.held (ValidParts.more Base6.held (ValidParts.more Base8.held (ValidParts.more Base10.held (ValidParts.more Base12.held (ValidParts.more Base14.held (ValidParts.more Base16.held (ValidParts.more Base18.held (ValidParts.more Base20.held (ValidParts.more Base22.held (ValidParts.more Base24.held (ValidParts.more Base26.held (ValidParts.more Base28.held (ValidParts.more Base30.held (ValidParts.more Base32.held (ValidParts.more Base34.held (ValidParts.more Base36.held (ValidParts.more Base38.held (ValidParts.more Base40.held (ValidParts.more Base42.held (ValidParts.more Base44.held (ValidParts.more Base46.held (ValidParts.more Base48.held (ValidParts.more Base50.held (ValidParts.more Base52.held (ValidParts.more Base54.held (ValidParts.more Base56.held (ValidParts.more Base58.held (ValidParts.more Base60.held (ValidParts.empty)))))))))))))))))))))))))))))))
theorem actualSeed : List.ofFn (fun x => (coeffL x, initial x)) = seeds groups := by
  have he : ∀ i : Fin 62, (coeffL i, initial i) = (seeds groups).get i := by
    intro i; fin_cases i <;> decide +kernel
  exact (congrArg List.ofFn (funext he)).trans (List.ofFn_get (seeds groups))
theorem base_pos : (List.range 125).all fun i => agrees (p0[i]?.getD 0) (packetSum groups i) 125 := by
  decide +kernel
theorem base_neg : agrees (W 0) (packetSum groups 0) 249 := by decide +kernel
#print axioms base_pos
#print axioms base_neg
#print axioms actualSeed
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
