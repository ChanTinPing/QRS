module

public import RayMomPacked0
public import RayMomPacked12
public import RayMomPacked24
public import RayMomPacked36
public import RayMomPacked48
public import RayMomPacked60
public import RayMomPacked72
public import RayMomPacked84
public import RayMomPacked96
public import RayMomPacked108
public import RayMomPacked120
@[expose] public section
set_option maxRecDepth 12000
set_option maxHeartbeats 0
namespace RayMom
def rows : Array (Array Nat) := #[row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63, row64, row65, row66, row67, row68, row69, row70, row71, row72, row73, row74, row75, row76, row77, row78, row79, row80, row81, row82, row83, row84, row85, row86, row87, row88, row89, row90, row91, row92, row93, row94, row95, row96, row97, row98, row99, row100, row101, row102, row103, row104, row105, row106, row107, row108, row109, row110, row111, row112, row113, row114, row115, row116, row117, row118, row119, row120]
def z (S T : Nat) : Nat := ((rows[S]?.getD #[])[T]?).getD 0
end RayMom
