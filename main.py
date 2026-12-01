import json,os,urllib.request as u
U=os.getenv("MAKEFUN_ENV_URL")
I=range(32)
V=[i//4 for i in I];F=[(i%4)*2+(i//4)%2 for i in I]
D=[1,1,-1,-1];E=[-1,1,-1,1]
S=[-1]*128;J=[-1]*128
for s in I:
 for d in range(4):
  a=V[s]+D[d];b=F[s]+E[d]
  S[s*4+d]=a*4+(b>>1) if 0<=a<8 and 0<=b<8 else -1
  a+=D[d];b+=E[d]
  J[s*4+d]=a*4+(b>>1) if 0<=a<8 and 0<=b<8 else -1
AV=[0,0,2,4,7,11,16,0]
MP=[0]*32;KP=[0]*32
for s in I:
 r=V[s];f=F[s];v=AV[r]
 if 2<=r<=5 and 2<=f<=5:v+=3
 if f in(0,7):v-=1
 if r==0:v+=(0,0,8,0,4,0,8,0)[f]
 MP[s]=v;KP[s]=3*(min(f,7-f)+min(r,7-r))-6
WM=[MP[31-s] for s in I];WK=[KP[31-s] for s in I]
PT=[MP,KP,WM,WK];DS=[(0,1),(2,3),(0,1,2,3)]
C=[15<<28,15];M=10**5;Y=130;B=20000
TT={};K=[0]*256;H=[0]*2048;T=[0]*4
def j(a,s,g,d,o,t,k,v,w,e):
 y=0
 for q in d:
  l=J[s*4+q];h=S[s*4+q]
  if l<0 or o>>l&1 or not t>>h&1:continue
  y=1;z=k|(1<<h);c=e*32+l
  if not g and C[w]>>l&1:v.append(a|(l<<5)|(z<<10)|(1<<42)|(c<<43))
  else:j(a,l,g,d,o&~(1<<h),t&~(1<<h),z,v,w,c)
 if not y and k:v.append(a|(s<<5)|(k<<10)|(e<<43))
def G(b,w,k,s):
 p=b if s==0 else w;t=w if s==0 else b;o=b|w;v=[];z=[]
 m=p
 while m:
  l=m&-m;h=l.bit_length()-1;m^=l
  g=k>>h&1;z.append((h,g,DS[2 if g else s]))
 for h,g,d in z:j(h,h,g,d,o&~(1<<h),t,0,v,s,32+h)
 if v:return v
 for h,g,d in z:
  for q in d:
   x=S[h*4+q]
   if x>=0 and not o>>x&1:v.append(h|(x<<5)|(((32+h)*32+x)<<43)|((1<<42) if not g and C[s]>>x&1 else 0))
 return v
def A(b,w,k,s,m,a,p,n):
 f=m&31;t=(m>>5)&31;c=(m>>10)&0xFFFFFFFF;z=(m>>42)&1
 g=k>>f&1;d=1 if s==0 else -1;u=s*2;e=2-u
 x=PT[u+g];p+=d*(x[t]-x[f])
 q=c
 while q:
  l=q&-q;h=l.bit_length()-1;q^=l;n-=1
  a+=d*(Y if k>>h&1 else 100);p+=d*(PT[e+1][h] if k>>h&1 else PT[e][h])
 if z:a+=d*(Y-100);p+=d*(PT[u+1][t]-PT[u][t])
 if s==0:b=b^(1<<f)|(1<<t);w&=~c
 else:w=w^(1<<f)|(1<<t);b&=~c
 k&=~c
 if k>>f&1:k=k&~(1<<f)|(1<<t)
 elif z:k|=1<<t
 return b,w,k,1-s,a,p,n
def N(b,w,k,s,a,p,n,d,al,be,q,u,v):
 T[0]+=1
 if T[2] and T[0]>=T[2]:T[1]=1;return 0
 if T[1]:return 0
 if u>=40:return 0
 mv=G(b,w,k,s)
 if not mv:return -M+q
 if v>=400:return 0
 if q>=128 or (d<=0 and not mv[0]>>10&0xFFFFFFFF):
  e=a+p+int(a*(24-n)/96)
  return e if s==0 else -e
 if d<0:d=0
 y=b|(w<<32)|(k<<64)|(s<<96)|(u<<97)
 e=TT.get(y);tm=-1
 if e and e[0]>=d:
  if e[2]==1 or (e[2]==2 and e[1]>=be) or (e[2]==3 and e[1]<=al):return e[1]
  tm=e[3]
 mv.sort(key=lambda m:(-(m==tm),-((m>>10&0xFFFFFFFF).bit_count()),-(m>>42&1),-(m==K[q*2]),-(m==K[q*2+1]),-H[s*1024+(m&1023)]))
 be2=-M-1;bm=mv[0];al0=al
 for m in mv:
  nb,nw,nk,ns,na,np,nn=A(b,w,k,s,m,a,p,n)
  z=-N(nb,nw,nk,ns,na,np,nn,d-1,-be,-al,q+1,0 if m>>10&0xFFFFFFFF else u+1,v+1)
  if T[1]:return 0
  if z>be2:be2=z;bm=m
  if z>al:al=z
  if al>=be:
   if not m>>10&0xFFFFFFFF and not m>>42&1:
    if K[q*2]!=m:K[q*2+1]=K[q*2];K[q*2]=m
    H[s*1024+(m&1023)]+=d*d+1
   break
 TT[y]=(d,be2,3 if be2<=al0 else 2 if be2>=be else 1,bm)
 return be2
def R(b,w,k,s,u,v,a,p,n):
 mv=G(b,w,k,s)
 if len(mv)==1:return mv[0]
 o=list(mv);be=mv[0];T[0]=0;T[1]=0
 for d in range(1,65):
  T[2]=0 if d==1 else B>>(T[3]//1400)
  al=-M-1;sc=[]
  for m in o:
   nb,nw,nk,ns,na,np,nn=A(b,w,k,s,m,a,p,n)
   z=-N(nb,nw,nk,ns,na,np,nn,d-1,-M-1,-al,1,0 if m>>10&0xFFFFFFFF else u+1,v+1)
   if T[1]:break
   sc.append((z,m))
   if z>al:al=z
  if T[1]:break
  sc.sort(key=lambda x:-x[0])
  o=[m for _,m in sc];be=o[0]
  if sc[0][0]>=M-128:break
 return be
def n(x):return chr(97+F[x])+str(V[x]+1)
def P(m):
 c=m>>43;p=[]
 while c:p.append(c&31);c>>=5
 return ''.join(map(n,p[-2::-1]))
def Q(p,y):
 return json.load(u.urlopen(u.Request(U+p,json.dumps(y).encode())))
def W(g):
 sq,s,qu=g["position"].split();b=w=k=a=p=n=0
 for i,ch in enumerate(sq):
  v='bBwW'.find(ch)
  if v>=0:
   n+=1;d=1 if v<2 else -1
   if v<2:b|=1<<i
   else:w|=1<<i
   if v&1:k|=1<<i
   a+=d*(Y if v&1 else 100);p+=d*PT[v][i]
 z=0 if s=='b' else 1;T[3]+=1
 return P(R(b,w,k,z,int(qu),g["plies"],a,p,n))
while True:
 g=Q("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":g=Q("/move",{"game":g["game"],"move":W(g)})
print(g["wins"],g["draws"],g["losses"])
