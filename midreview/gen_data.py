from enumerate import common
from pathlib import Path

params={23:(128,1660,4,2,28,15300),32:(256,2658,1,4,41,24000)}

def emit(k,N=None):
    L,U,J,lo,hi,budget=params[k]
    if N is None:N=U+J+1
    F=common(17)//13 if k=="17weak" else common(k)//17 if k==18 else common(k)
    ds=[i for i in range(1,N) if F%i==0]
    fwd=sum(1<<(13*i) for i in ds)
    rev=sum(1<<(13*(N-i)) for i in ds)
    pad=sum(4095<<(13*i) for i in range(2*N))
    mask=sum(1<<(13*i) for i in range(L,U+1))
    return f'''def plan{k} : Plan :=
  ⟨⟨{F},{N},
    {fwd:#x},
    {rev:#x},
    {pad:#x}⟩,
  {L},{U},{J},{lo},{hi},{budget},
  {mask:#x}⟩
'''
if __name__=='__main__':
    text='''import SunKernel

/-! Packed divisor masks and the two four-site verification ranges. -/

namespace SunPack

''' + '\n'.join(emit(k)for k in params)+'\nend SunPack\n'
    Path('SunMasks.lean').write_text(text)
