module

public import SATDotRayP0
public import SATDotRayP12
public import SATDotRayP24
public import SATDotRayP36
public import SATDotRayP48
public import SATDotRayP60
public import SATDotRayP72
public import SATDotRayP84
public import SATDotRayP96
public import SATDotRayP108
public import SATDotRayP120
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Response.SATSign.Middle.NorthFinite.RayMoment.Generated
def positives : Array (Array ℕ) := #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124]
def V (k i : ℕ) := ((positives[k]?.getD #[])[i]?).getD 0
def testFrom (a b : ℕ) := (List.range (b-a)).all fun k => ptestRow V (a+k)
end Response.SATSign.Middle.NorthFinite.RayMoment.Generated
