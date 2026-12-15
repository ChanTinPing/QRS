"""Check the geometric Schur test in GEOMETRIC-ROWS.md with integer arithmetic."""
import ast
from fractions import Fraction
from pathlib import Path


def data():
    source = Path(__file__).resolve().parents[1] / "planting" / "verify_null_arm.py"
    tree = ast.parse(source.read_bytes(), str(source))
    return {n.targets[0].id: ast.literal_eval(n.value) for n in tree.body
            if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)
            and n.targets[0].id in ("armraw", "raw")}


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tables = data()
    arms = tables["armraw"]
    rows = tables["raw"][:13]
    assert len(arms) == 62 and [r[0] for r in rows] == list(range(1, 14))
    scale = 10**22
    assert sum(w for _, w in arms) == scale
    assert all(0 < a <= scale and 0 < w <= scale for a, w in arms)
    poles = [(8, 3095), (32, 4971), (65, 1888), (100, 46)]
    assert sum(w for _, w in poles) == 10000
    assert 4*(640018*99+830000) < 26*10**7
    unit = 10**12
    upper = [0]*13
    for a, u in arms:
        for b, v in arms:
            for z, w in poles:
                den = 100*a*scale+(scale-a)*(100-z)*b
                ratio = a*(100*scale-(100-z)*b)
                assert 0 <= ratio <= den
                num = u*v*w*100*a*b
                bot = scale**2*10000*den
                for i in range(13):
                    upper[i] += num*unit//bot+1
                    num *= ratio
                    bot *= den
    for i, (_, _, hi) in enumerate(rows):
        value = sum(Fraction(w, 10000)*Fraction(z, 100)**i
                    for z, w in poles if i < 12 or z == 100)
        paid = (Fraction(1280036, 100000)*Fraction(hi, 10**10)
                *(Fraction(upper[i], unit)+Fraction(26, 10**6)))
        diff = Fraction(9036, 10000)*value-paid
        print(i, upper[i], diff*unit//1)
        assert diff > Fraction(16, 100000)


if __name__ == "__main__":
    check()
