"""Export ephemeral fixtures for the signed Lean face replay (Python + NumPy)."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "planting"))
from verify_integer_matrix import N, T, W, enclose, fine, np, raw_matrix, rawbox, score, table, tangent
from verify_faces import coarse
def put(file, J, l, u, b, eta, hi, expected):
    x0,x1,p0,r0=enclose(J,hi,l,u,eta,b,110)
    actual=score(J,hi,x0,x1,p0,r0,eta,b)
    assert actual==expected
    cond=[N,l.shape[1],b,eta,*W,*[hi[2+i//T+i%T] for i in range(N)],*expected]
    with open(file,'wb') as f:
        f.write(np.asarray(cond,dtype='<i8').tobytes())
        for A in (J,l,u,x0,x1):
            f.write(np.asarray(A,dtype='<i8').tobytes())

if __name__=="__main__":
    dest = Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd()
    dest.mkdir(parents=True, exist_ok=True)
    lo,hi=table()
    K,R=raw_matrix()
    eta,b=tangent(73)
    J=np.maximum(coarse(K,R,eta,b,383,hi),0)
    l,u=rawbox(lo,hi,[372,383],False)
    l[0]=u[0]
    put(dest / "face_low.raw",J,l,u,b,eta,hi,[-1105148])
    eta,b=tangent(70)
    J=fine(K,R,eta,b,299,hi)
    l,u=rawbox(lo,hi,[383,393],True)
    L=np.zeros((N,2),dtype=np.int64);U=np.repeat(u,2,axis=1)
    L[0,0]=U[0,0]=l[0,0];L[0,1]=U[0,1]=u[0,0]
    put(dest / "face_mixed.raw",J,L,U,b,eta,hi,[-30954381,-1890981])
    print("Exported checked reference faces",flush=True)
