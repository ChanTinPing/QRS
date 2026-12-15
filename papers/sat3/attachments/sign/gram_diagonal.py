"""Real 3-SAT, moving price (7). Common-diagonal integer check for the scalar Gram arm.
Run python3 -I -B gram_diagonal.py in this directory. Uses only the standard library.
The small table is auxiliary. It is checked against the actual REAL-GRID atoms.
"""
import ast
from fractions import Fraction as F
from math import isqrt, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def read_table(path, key):
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(
            isinstance(t, ast.Name) and t.id == key for t in node.targets
        ):
            return ast.literal_eval(node.value)
        if isinstance(node, ast.FunctionDef) and node.name == key:
            return ast.literal_eval(node.body[0].value.args[0])
    raise ValueError(key)


base = Path(__file__).resolve().parent
grid = base.parent / "model" / "real-grid.py"
raw = read_table(grid, "raw")
full = read_table(grid, "compressed")
atoms = [(3,4449997), (14,15390047), (30,24736464), (49,23222975),
         (70,16813940), (94,9433154), (120,3969416), (148,1477363),
         (181,417956), (220,79639), (272,9049)]
P = 10**8
R = F(31,32)
N, L = 201, 73
assert sum(w for _,w in full) == 10**18 and sum(w for _,w in atoms) == P
assert all(w > 0 and 0 <= i <= 860 for i,w in full+atoms)
assert len(atoms) == 11 and len(full) == 84
assert all(a < b for (a,_,_), (b,_,_) in zip(raw,raw[1:])) and raw[0][0] == 1


# Gram distance by a centered log series. Each log is low by < 1e-18.
U = 10**22
def log_units(x):
    z = (x-1)/(x+1)
    assert 0 <= z <= F(1,3)
    n = int(U*z)
    u = n
    out = 0
    for k in range(1,48,2):
        out += 2*u//k
        u = u*n*n//(U*U)
    return out


def gap():
    diff = {}
    for i,w in full:
        diff[i] = diff.get(i,0)+w
    for i,w in atoms:
        diff[i] = diff.get(i,0)-w*10**10
    c = log_units(1/R)
    t = 0
    for i,w in diff.items():
        for j,v in diff.items():
            if i > j:
                continue
            log = i*c-log_units(1+(1-R**i)*R**(j-i))
            t += (1 if i == j else 2)*w*v*log
    return F(t,U*10**36)+F(4*861,10**18)


delta2 = gap()
assert 0 < delta2 < F(8,10**6)**2
print("auxiliary squared Gram distance, upper in 1e-18:", 1+int(delta2*10**18))


# A reciprocal at node (i,j) depends only on i-j and i+j.
Q = [F(v,100) for v in [0,20,54,56,99]]
G = [F(v,10**5) for v in [48806,6759,15818,28277,340]]
alpha = F("1.073")
t = F(".27")
beta = sum(q*g for q,g in zip(Q,G))*(1-t)**2/(t*t*(2-t))
T = F(".44774")
rate = F("12.80036")
K = N+L
H = 10**10


# Upper and lower reciprocals for all grid nodes by common diagonal expansion.
# The sign is chosen after grouping identical kernels, before summing different kernels.
from functools import lru_cache

ZDEN = 7300
PREC = 10**9

@lru_cache(None)
def diagonal(c,e,i,j,upper):
    # Here min(i,j)=0. Moving by h nodes on the diagonal is multiplication
    # of the quadratic term in massZ by z=R^(2h).
    assert 0 <= i <= K and 0 <= j <= K and i*j == 0
    assert 0 < c <= ZDEN and 0 < e <= ZDEN
    layer = [0]*5
    for a,w in atoms:
        for b,v in atoms:
            x = 2*i+a
            y = 2*j+b
            den = c*31**x*32**y + e*31**y*32**x
            nu = ZDEN*31**(i+j+a+b)*32**(i+j)
            sq = c*e*31**(x+y)
            assert 0 <= 2*sq <= den*ZDEN
            m = PREC*nu//den + upper
            q = PREC*sq//(den*ZDEN) + upper
            for k in range(5):
                layer[k] += w*v*m*q**k
    if upper:
        layer[4] *= 2
    return layer

def table(which):
    co = {}
    def add(c,e,z):
        co[c,e] = co.get((c,e),0)+rate*z
    for q,g in zip(Q,G):
        add(1-q,F(1),g)
        if which:
            add(F(1),1-q,g*alpha)
    if which:
        add(F(1),F(1),-alpha*(1+beta))
        add(1-t,F(1),alpha*beta)
        add(F(1),1-t,alpha*beta)
        l = (1-2*t)/(1-t)
        add(l,l,-alpha*beta*l/(1-t))

    den = lcm(*(z.denominator for z in co.values()))
    total = 0
    parts = []
    for (c,e),z in co.items():
        total += 1+isqrt(int(z*z*10**12/(c*e)))
        assert (z*den).denominator == (c*ZDEN).denominator == (e*ZDEN).denominator == 1
        parts.append((int(c*ZDEN),int(e*ZDEN),int(z*den)))
    assert total < (17 if not which else 93)*10**6

    @lru_cache(None)
    def group(i,j,positive):
        return [sum(abs(w)*diagonal(c,e,i,j,positive)[k]
                    for c,e,w in parts if (w>0)==positive) for k in range(5)]

    def upper(i,j):
        h = min(i,j)
        z = PREC*31**(2*h)//32**(2*h)
        def leg(u):
            coeff = group(i-h,j-h,u)
            return sum(coeff[k]*(z+u)**k*PREC**(8-2*k) for k in range(5))
        out = H*(leg(True)-leg(False))
        return -((-out)//(den*P**2*PREC**9))
    return upper

f0 = table(False)
f1 = table(True)
single = [f0(0,j) for j in range(K+1)]
boundary = [f1(0,j) for j in range(K+1)]
assert min(boundary[:L+1]) > 3*H//10


def upper_c(j):
    if j == 1:
        return F(raw[0][2],10**10)
    for (a,_,p),(b,_,q) in zip(raw,raw[1:]):
        if a < j <= b:
            return F(p*(b-j)+q*(j-a),10**10*(b-a))
    raise ValueError(j)


C = 10**10
hc = [sum(g*q**k for g,q in zip(G,Q))/upper_c(k+1) for k in range(400)]
hd = [k*(k-1)*x for k,x in enumerate(hc)][2:]


def eleval(poly,j,up):
    def ceil(x):
        return -(-x.numerator//x.denominator)
    y = (1-R**(2*j))*C
    y = ceil(y) if up else int(y)
    z = 0
    for x in reversed(poly):
        z = (z*y+C-1)//C+ceil(x*C) if up else z*y//C+int(x*C)
    return F(z,C)


# Small D before splitting: E[sqrt(AB)/b] <= (4+5)/4 by the scalar inverse cap.
assert F('1.954')*eleval(hc,L,False) > 60 > rate*F('1.97')*F('2.25')
assert rate*F("1.97")*F(".31")*2*R**(N-L) < F(".30")
s = F(".065")**2/8
assert F(1,7811) <= s/4 and (1-R**2)**2/R <= 8*s
p0 = 2*(F("7.1e-6")+F("8e-6"))+F(".142")*s/4
p1 = p0+F(".142")*s/4
errs = 17*p0+T*(93+17)*p1+T*T*93*p1
ob = []
for j in range(L+1):
    row = [f1(i,j) for i in range(N+1)]
    h = R**j*eleval(hc,j,False)
    a = max(x+y for x,y in zip(row,single[j:j+N+1]))
    b = max(max(boundary[j:]),max(row))
    assert min(a,b) > 3*H//10
    ob.append(F("1.954")*h-(single[j]+T*a+T*T*b)/H-errs)
margin = []
for j in range(L):
    dd = R**j*(eleval(hc,j+1,True)/4+R**(4*j)*eleval(hd,j+1,True))
    margin.append(min(ob[j],ob[j+1])-F("1.954")*dd*s)
assert min(margin) > F(".00308737")
print("PASS (7): worst cell", margin.index(min(margin)),
      "lower margin in 1e-9", int(min(margin)*10**9))

print(diagonal.cache_info())
