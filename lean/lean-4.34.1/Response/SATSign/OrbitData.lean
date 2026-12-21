module

public import Response.SATSign.GridCore
@[expose] public section

namespace Response.SATSign

/-! The proposed invariant box of INTEGER-ORBIT §4. Membership of the actual
orbit uses the update enclosure; the literal data and the checks below alone
make no claim about the selected law. -/

def orbitScale : Int := 2^108

def orbitRows : List (Nat × Int × Int) :=
  [(1, 4291990799, 4291995953),
   (2, 2672612650, 2672628638),
   (3, 1918211014, 1918231269),
   (4, 1483542034, 1483563738),
   (5, 1201681240, 1201703210),
   (6, 1004597915, 1004619648),
   (7, 859379518, 859400799),
   (8, 748164749, 748185482),
   (9, 660425575, 660445728),
   (10, 589556762, 589576345),
   (11, 531206653, 531225681),
   (12, 482393103, 482411621),
   (13, 441005153, 441023172),
   (14, 405507392, 405524968),
   (15, 374756944, 374774104),
   (16, 347885910, 347902665),
   (17, 324223725, 324240101),
   (18, 303244371, 303260390),
   (19, 284529544, 284545249),
   (20, 267742594, 267757998),
   (21, 252609629, 252624746),
   (22, 238905634, 238920480),
   (23, 226444099, 226458686),
   (24, 215069162, 215083507),
   (25, 204649616, 204663731),
   (26, 195074250, 195088147),
   (27, 186248196, 186261909),
   (28, 178090090, 178103623),
   (29, 170529736, 170543097),
   (30, 163506280, 163519479),
   (31, 156966722, 156979769),
   (32, 150864698, 150877598),
   (33, 145159482, 145172237),
   (34, 139815152, 139827778),
   (35, 134799930, 134812431),
   (36, 130085589, 130097968),
   (40, 113772146, 113784100),
   (45, 97791697, 97803188),
   (50, 85291719, 85302880),
   (56, 73520481, 73531302),
   (63, 62909835, 62920342),
   (70, 54653010, 54663295),
   (78, 47241415, 47251471),
   (87, 40730540, 40740440),
   (97, 35093645, 35103437),
   (108, 30259228, 30268957),
   (120, 26136502, 26146253),
   (134, 22394065, 22403882),
   (149, 19281100, 19291032),
   (166, 16538055, 16548190),
   (185, 14163760, 14174097),
   (206, 12132591, 12143214),
   (229, 10407539, 10418544),
   (255, 8897102, 8908531),
   (284, 7596529, 7608489),
   (316, 6488867, 6501380),
   (351, 5551709, 5564888),
   (390, 4743313, 4757268),
   (433, 4053588, 4068418),
   (481, 3458161, 3473982),
   (534, 2950144, 2967069),
   (593, 2513369, 2531497),
   (659, 2136767, 2156236),
   (732, 1816038, 1836979),
   (813, 1542021, 1564560),
   (903, 1307705, 1332050),
   (1003, 1107480, 1133863),
   (1114, 936662, 965272),
   (1237, 791162, 822218),
   (1374, 666603, 700379),
   (1526, 560426, 597182),
   (1593, 521564, 559642)]

def alphaNumerators : Box := ⟨42667842939637, 42667842940246⟩

def alphaScale : Int := 10000000000000

/-- Inward rounding is correct here: this is the proposed invariant sub-box
of the public rational endpoints, not an enclosure of a computed update. -/
def orbitLimits : List (Nat × Box) := orbitRows.map fun (i, l, u) =>
  (i, ⟨ceilDiv (l * orbitScale) 10000000000, u * orbitScale / 10000000000⟩)

/-- The initial point is enclosed by outward rounding of the half-power. -/
def orbitInit : List (Nat × Box) := orbitRows.map fun (i, _, _) =>
  (i, ⟨orbitScale / 2^i, ceilDiv orbitScale (2^i)⟩)

theorem orbitLimits_wellFormed :
    orbitLimits.length = 72 ∧
    (orbitLimits.map Prod.fst).Pairwise (· < ·) ∧
    (orbitLimits.map Prod.fst).head? = some 1 ∧
    (orbitLimits.map Prod.fst).getLast? = some 1593 ∧
    orbitLimits.all (fun (_, I) => 0 < I.lo && I.lo ≤ I.hi && I.hi < orbitScale) = true := by
  decide +kernel

theorem orbitInit_wellFormed :
    orbitInit.length = 72 ∧
    orbitInit.all (fun (_, I) => 0 ≤ I.lo && I.lo ≤ I.hi && I.hi ≤ orbitScale) = true := by
  decide +kernel

end Response.SATSign
