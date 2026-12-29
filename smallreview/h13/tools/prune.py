from verify import *
def simplify(gr,w):
    menus={}
    peak=[];total=0
    for n,(key,slices) in enumerate(gr.items()):
        p,r,q,hi=key
        H=max(slices)
        d=need(p,r)
        slots=[(i,b,menu(d,i,b,7*q,H)) for i,b in hi]
        pitch=12*H+1
        size=pitch*(H+1)
        clip=(1<<size)-1
        history=[1]
        for i,b,opts in reversed(slots):
            V=0
            for x in opts:V|=history[-1]<<((pitch+i)*x)
            history.append(V&clip)
        wanted=sum(w[key,h]<<(pitch*h) for h in slices)
        assert wanted&history.pop()==wanted
        out=[]
        for i,b,opts in slots:
            prior=history.pop()
            stride=pitch+i
            # Prioritize increments giving the greatest overlap.
            if len(opts)>3:
                opts=sorted(opts,key=lambda x:-(wanted&(prior<<(stride*x))).bit_count())
            required=0;use=[]
            for x in opts:
                overlap=wanted&(prior<<(stride*x))
                if overlap:
                    required|=overlap>>(stride*x)
                    use.append(x)
                    wanted^=overlap
                    if not wanted:break
            assert not wanted and use
            out.append((i,b,sorted(use)))
            wanted=required
        assert wanted==1
        menus[key]=out
        c=sum(len(o) for _,_,o in out)
        peak.append((size*c,H,c,q,p,r,n))
        total+=size*c
        if (n+1)%100==0:print('checked grids',n+1,round(process_time(),2),'CPU seconds',flush=True)
    print('Pruned GB',round(total/8e9,3),'worst MB,H,c,q,P,R,n',[(round(a/8e6),*v) for a,*v in sorted(peak,reverse=True)[:9]],flush=True)
    return menus
def shape(gr,w):
    shape=defaultdict(int)
    hist=Counter()
    for key,slices in gr.items():
        p,r,q,hi=key
        for h,l in slices.items():
            stretch=q//18
            Y=pack(y*stretch for y in bits(w[key,h]))
            for _,pos,s in l:
                D=p*s
                assert D%18==0
                b,a=divmod(pos,18)
                shape[a,D//18]|=Y<<b
                hist[a]+=1
    cols=[0]*18;mask=(1<<M)-1
    for (a,width),word in shape.items():
        reduced=(word|(word>>width))&((1<<width)-1)
        assert not word>>(width*2)
        for t in range(0,M,width):cols[a]|=reduced<<t
    table=bytes(int(f'{i:08b}'[::-1],2) for i in range(256))
    gaps=[]
    for a,v in enumerate(cols):
        opp=cols[-a]
        flip=int.from_bytes(opp.to_bytes((M+7)//8,'little').translate(table),'big')>>(-M%8)
        bits_kept=v|(flip if a else (flip<<1))
        gaps.append(M-(bits_kept&mask).bit_count())
    print('Channel counts',hist,'gaps',gaps,flush=True)
    assert sum(gaps)==0
