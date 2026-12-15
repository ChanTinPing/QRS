"""Emit strict kernel proofs for the eight chord-ray windows.
Run inside an empty build directory containing NorthProduction and its imports:
python3 produce.py /path/to/north-export24-verified /path/to/chord
No solver or floating-point operation is needed for generation or checking.
"""
import argparse, gzip, hashlib, json
from pathlib import Path
import numpy as np

parser=argparse.ArgumentParser()
parser.add_argument("payload",type=Path)
parser.add_argument("rays",type=Path)
args=parser.parse_args()
assert __debug__
n=2496
with gzip.open(args.payload/"matrix.npy.gz","rb") as f: M=np.load(f,allow_pickle=False)
ci=json.loads((args.payload/"input.json").read_text())
assert M.shape==(n,n) and M.dtype==np.dtype("<i8") and np.array_equal(M,M.T)
assert hashlib.sha256(M.tobytes()).hexdigest()==ci["sha256_int64"]=="24840f18dc9e111caf162e90df5b17bcfd57dad9f2bbff28945d5df6e07a4bc9"
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
files=[args.rays/f"rays-{b:02}.json" for b in range(8)]
sources={f.name:sha(f) for f in files}
sources["matrix.npy"]=ci["sha256_int64"]
Path("CHORD-SOURCES.json").write_text(json.dumps(sources,sort_keys=True,indent=2)+"\n")
def raw64(a):
    assert len(a)==n and all(-(1<<63)<=x<1<<63 for x in a)
    data=''.join(f'{x%(1<<64):016x}' for x in a)
    assert bytes.fromhex(data)==np.array(a,dtype=">i8").tobytes()
    return 'raw64 "'+data+'"'
def raw128(a):
    assert len(a)==n and all(-(1<<127)<=x<1<<127 for x in a)
    data=''.join(f'{x%(1<<64):016x}{(x>>64)%(1<<64):016x}' for x in reversed(a))
    assert len(data)==32*n
    return 'raw64 "'+data+'"'
def save(name,lines):
    Path(name+".lean").write_text("\n".join(lines)+"\n")
opts=['set_option maxHeartbeats 0','set_option maxRecDepth 24000',
      'open Response.SATSign.Middle.NorthFinite',
      'open Response.SATSign.Middle.NorthFinite.Pack.Batch','namespace NorthCert']
s=['import NorthProduction']+opts
for band,f in enumerate(files):
    t,p,m=json.loads(f.read_text())
    for a in [t,p,m]:
        assert len(a)==n and all(type(x)==int and 0<=x<2**42 for x in a)
    sm=[x+y for x,y in zip(p,m)]
    dm=[x-y for x,y in zip(p,m)]
    rows=[];tots=[];difs=[]
    for v in M:
        a=v.tolist()
        rows.append(sum(x*y for x,y in zip(a,t)))
        tots.append(sum(abs(x)*y for x,y in zip(a,sm)))
        difs.append(sum(x*y for x,y in zip(a,dm)))
    s.append(f'namespace Band{band}')
    for k,a in [('t',t),('p',p),('m',m)]:
        s.append(f'def {k} : ℕ := '+raw64(a[::-1]))
    for k,a in [('row',rows),('tot',tots),('dif',difs)]:
        s.append(f'def {k} : ℕ := '+raw128(a))
    s.append('def data : RayData := ⟨t,p,m,row,tot,dif⟩')
    s.append('theorem valid : good data := by decide +kernel')
    s.append(f'end Band{band}')
    print("outputs",band,flush=True)
s+=['def allData : List RayData := ['+', '.join(f'Band{b}.data' for b in range(8))+']',
    '#print axioms Band7.valid','end NorthCert']
save('NorthRayData',s)
for k in range(78):
    start=k*32
    s=['import NorthRayData']+opts+[f'namespace Block{k}']
    for i in range(start,start+32):
        s.append(f'def z{i} : ℕ := '+raw64(M[i].tolist()))
    s.append('def rows : List ℕ := ['+', '.join(f'z{i}' for i in range(start,start+32))+']')
    s.append(f'theorem ok : check allData {start} rows := by decide +kernel')
    s.append('theorem len : rows.length = 32 := by rfl')
    s+=['#print axioms ok',f'end Block{k}','end NorthCert']
    save(f'NorthBlock{k}',s)
s=[f'import NorthBlock{k}' for k in range(78)]+opts
s+=['def xs78 : List ℕ := []','theorem ok78 : check allData 2496 xs78 := by rfl']
for k in reversed(range(78)):
    s+=[f'def xs{k} : List ℕ := Block{k}.rows ++ xs{k+1}',
        f'theorem ok{k} : check allData {k*32} xs{k} := check_append Block{k}.ok ok{k+1} rfl']
s+=['theorem hlen : xs0.length = 2496 := by decide +kernel','def A := matrix xs0']
for b in range(8):
    s.append(f'namespace Band{b}')
    s.append('''theorem products :
    RayProducts A (fun i=>vec data.t i.val) (fun i=>vec data.p i.val)
      (fun i=>vec data.m i.val) (fun i=>vec128 data.row i.val) (fun i=>vec128 data.tot i.val)
      (fun i=>vec128 data.dif i.val) :=
  products_of_check ok0 hlen (by simp only [allData,List.mem_cons,List.not_mem_nil]; tauto) valid''')
    s+=['#print axioms products',f'end Band{b}']
s+=['end NorthCert']
save('NorthAllProducts',s)
print("sources ready",flush=True)
