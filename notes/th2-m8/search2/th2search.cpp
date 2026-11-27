// th2search.cpp -- independent exhaustive search for minimum monotone {AND,OR}
// fan-in-2 circuits computing T_2^n ("at least two of n inputs are 1").
//
// Representation: a wire is its 0/1 vector on the nonzero points of weight <= 2
// (n singletons, C(n,2) pairs).  Bit layout: pair {i<j} at bit j(j-1)/2+i
// (colex), singleton i at bit C(n,2)+i.  Vectors are compared as integers.
//
// Modes
//   direct : DFS over straight-line programs of exactly S gates (all rules in RULES.md)
//   lift   : lift (n-1)-variable value sets V (|V| = S-c) to n variables, the new
//            variable n-1 having exactly c collapsed gates
//   canon  : canonical forms (under S_n) of value sets, dedup
//   profile: per-variable collapse counts of value sets
//
// See RESULT.md for the justification of every pruning rule.
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;
#ifndef ZW
#define ZW 4
#endif

struct ZS { u64 w[ZW]; };
static inline bool zinter(const ZS&a,const ZS&b){u64 x=0;for(int i=0;i<ZW;i++)x|=a.w[i]&b.w[i];return x!=0;}
static inline void zorEq(ZS&a,const ZS&b){for(int i=0;i<ZW;i++)a.w[i]|=b.w[i];}
static inline void zset(ZS&a,int z){a.w[z>>6]|=1ULL<<(z&63);}

static int n,S,NPAIR,NPTS,NCH;
static int pbit[8][8], sbit[8];
static int ptA[64], ptB[64];          // point -> (i,j); j=-1 for a singleton
static u64 INP[8], TGT;
static int Mtab[16];
static ZS coverTab[5][256];
static ZS DOM; static int bnd[256]; static int tbnd[256];  // bnd: used bound (may be capped); tbnd: true s-M(n-|Z|)
static int CAP1=-1;     // optional cap on the collapse count for |Z|=1 ("case B" searches)
static int CAPv[16]={-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1}; // caps for |Z|=m (residual searches)
static int LT=1;        // lift: number of zeroed variables (the last LT ones)
static bool firstOnly=false, abortBase=false; static long long maxBases=-1;
static bool FUTZ=false; static bool SYMU=false; static int maxDepth=-1; // R6: future-collapse lower bound from unused wires with zero restriction

static void setupPoints(int nn){
  n=nn; NPAIR=n*(n-1)/2; NPTS=NPAIR+n; NCH=(NPTS+7)/8;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){int b=j*(j-1)/2+i; pbit[i][j]=pbit[j][i]=b; ptA[b]=i; ptB[b]=j;}
  for(int i=0;i<n;i++){sbit[i]=NPAIR+i; ptA[NPAIR+i]=i; ptB[NPAIR+i]=-1;}
  TGT=(1ULL<<NPAIR)-1;
  for(int i=0;i<n;i++){u64 v=1ULL<<sbit[i]; for(int j=0;j<n;j++) if(j!=i) v|=1ULL<<pbit[i][j]; INP[i]=v;}
}

// Z ranges over subsets of [n] (bitmask).  DOM = {Z : 1<=|Z|<=n-2}; bnd[Z] = S - M(n-|Z|).
// cover(D) = { Z in DOM : every point of D meets Z } = { Z : D restricted to the
// points avoiding Z is empty }.
static bool setupZ(){
  if((1<<n) > 64*ZW){fprintf(stderr,"ZW too small\n"); exit(2);}
  memset(&DOM,0,sizeof DOM);
  bool neg=false;
  for(int z=0;z<(1<<n);z++){int pc=__builtin_popcount(z);
    if(pc>=1 && pc<=n-2){zset(DOM,z); bnd[z]=S-Mtab[n-pc]; tbnd[z]=bnd[z]; if(pc==1 && CAP1>=0 && CAP1<bnd[z]) bnd[z]=CAP1; if(CAPv[pc]>=0 && CAPv[pc]<bnd[z]) bnd[z]=CAPv[pc]; if(bnd[z]<0) neg=true;} else bnd[z]=1000;}
  for(int c=0;c<5;c++) for(int v=0;v<256;v++){
    ZS r; for(int i=0;i<ZW;i++) r.w[i]=~0ULL;
    for(int t=0;t<8;t++) if((v>>t)&1){int p=8*c+t; ZS h; memset(&h,0,sizeof h);
      if(p<NPTS) for(int z=0;z<(1<<n);z++){ if(((z>>ptA[p])&1) || (ptB[p]>=0 && ((z>>ptB[p])&1))) zset(h,z);}
      for(int i=0;i<ZW;i++) r.w[i]&=h.w[i];}
    if(c==0) for(int i=0;i<ZW;i++) r.w[i]&=DOM.w[i];
    coverTab[c][v]=r;}
  return neg;
}
static inline ZS cover(u64 D){
  ZS r=coverTab[0][D&255];
  for(int c=1;c<NCH;c++){const ZS&t=coverTab[c][(D>>(8*c))&255]; for(int i=0;i<ZW;i++) r.w[i]&=t.w[i];}
  return r;
}

// ---------------------------------------------------------------- permutations
static vector<array<int,8>> perms;
static vector<u64> mapTab;      // [perm][chunk][256]
static vector<size_t> permIdx;  // permutations used by canonOK (non-identity)
static inline u64 mapVecP(size_t p,u64 v){const u64*T=&mapTab[p*5*256]; u64 r=0; for(int c=0;c<NCH;c++) r|=T[c*256+((v>>(8*c))&255)]; return r;}
static u64 mapVecPi(const int*pi,u64 v){u64 r=0; while(v){int b=__builtin_ctzll(v); v&=v-1;
  int i=ptA[b], j=ptB[b]; if(j<0) r|=1ULL<<sbit[pi[i]]; else r|=1ULL<<pbit[pi[i]][pi[j]];} return r;}
static void setupPerms(){
  array<int,8> p; for(int i=0;i<8;i++) p[i]=i;
  do{ perms.push_back(p);} while(next_permutation(p.begin(),p.begin()+n));
  // identity is perms[0]
  mapTab.assign(perms.size()*5*256,0);
  for(size_t q=0;q<perms.size();q++) for(int c=0;c<5;c++) for(int v=0;v<256;v++){
    u64 x=0; for(int t=0;t<8;t++) if((v>>t)&1){int b=8*c+t; if(b<NPTS) x|=mapVecPi(perms[q].data(),1ULL<<b);}
    mapTab[(q*5+c)*256+v]=x;}
  permIdx.clear(); for(size_t q=1;q<perms.size();q++) permIdx.push_back(q);
}

// ---------------------------------------------------------------- search state
static u64 wv[48]; static int wa[48], wb[48]; static int wop[48];
static bool unusedW[48]; static int U;
struct Frame{ uint8_t cnt[256]; ZS K; };
static Frame F[48];
static long long nodes[48];
static int D_canon=0;       // canonical (symmetry) check at depths <= D_canon (direct mode)
static int splitDepth=-1, NW=1, WID=0; static long long splitCtr=0;
static long long nSol=0; static int printMax=3;
static unordered_set<string> solSets;
static bool liftMode=false; static int liftC=0; static vector<u64> V; static bool vUsed[32]; static int cc=0;
static int NPAIRm; static u64 INPm[8];
static chrono::steady_clock::time_point T0;
static long long totalNodes=0;

static inline u64 rho(u64 w){ // zero the last LT variables, express in (n-LT)-variable layout
  return (w & ((1ULL<<NPAIRm)-1)) | (((w>>NPAIR) & ((1ULL<<(n-LT))-1)) << NPAIRm);
}

static bool verifyCircuit(int out){
  // evaluate on all 2^n assignments, compare with T_2^n
  int W=n+S;
  for(int x=0;x<(1<<n);x++){
    unsigned char val[48];
    for(int i=0;i<n;i++) val[i]=(x>>i)&1;
    for(int g=n;g<W;g++) val[g]= wop[g]? (val[wa[g]]|val[wb[g]]) : (val[wa[g]]&val[wb[g]]);
    int want = __builtin_popcount(x)>=2;
    if(val[out]!=want) return false;
  }
  return true;
}
static void wireName(int w,char*buf){ if(w<n) sprintf(buf,"x%d",w); else sprintf(buf,"g%d",w-n+1); }
static void printCircuit(FILE*f){
  for(int g=n;g<n+S;g++){char A[16],B[16]; wireName(wa[g],A); wireName(wb[g],B);
    fprintf(f,"  g%d = %s %s %s   [%0*llx]\n",g-n+1,A,wop[g]?"OR ":"AND",B,(NPTS+3)/4,(unsigned long long)wv[g]);}
}

static bool canonOK(int k){
  unsigned deps[48];
  for(int j=0;j<k;j++){int g=n+j; deps[j]=0; if(wa[g]>=n) deps[j]|=1u<<(wa[g]-n); if(wb[g]>=n) deps[j]|=1u<<(wb[g]-n);}
  for(size_t pi=0;pi<permIdx.size();pi++){ size_t p=permIdx[pi];
    u64 mv[48]; for(int j=0;j<k;j++) mv[j]=mapVecP(p,wv[n+j]);
    unsigned placed=0;
    for(int t=0;t<k;t++){
      u64 best=~0ULL; int bj=-1;
      for(int j=0;j<k;j++) if(!((placed>>j)&1) && (deps[j]&~placed)==0 && mv[j]<best){best=mv[j]; bj=j;}
      u64 ref=wv[n+t];
      if(best<ref) return false;
      if(best>ref) break;
      placed|=1u<<bj;
    }
  }
  return true;
}

// R8 (restricted usage).  Under Z the non-collapsed gates form a circuit R_Z for
// T_2^{n-|Z|}.  rep[w][Z] = the non-collapsed wire whose restriction equals w_Z (-1 if 0).
// A wire of R_Z is "read" when a non-collapsed gate has an operand represented by it.
// U_Z = #wires of R_Z not read.  Only non-collapsed future gates change U_Z, each by >= -1.
// At the end every input of R_Z is read and every unread gate other than the output is not
// an ancestor of the output, so collapsed_Z + (U_Z^final - 1) <= s - M(n-|Z|).  With f_c
// future collapses: U_Z - 1 <= r + slack_Z - 2 f_c, and f_c >= ceil(u0_Z/2) by R6.
static bool RUSE=false;
static int8_t rep[48][256];
struct RFrame{ uint32_t rd[256]; uint32_t nc[256]; };
static RFrame RF[48];
static void ruInit(){
  for(int i=0;i<n;i++) for(int z=0;z<(1<<n);z++) rep[i][z]= ((z>>i)&1)? -1 : i;
  for(int z=0;z<(1<<n);z++){ RF[0].rd[z]=0; uint32_t m=0; for(int i=0;i<n;i++) if(!((z>>i)&1)) m|=1u<<i; RF[0].nc[z]=m; }
}
// called after gate g (wire index g=n+k) was pushed with collapse family C (within DOM)
static void ruPush(int k,int g,const ZS&C){
  memcpy(&RF[k+1],&RF[k],sizeof(RFrame));
  u64 w=wv[g]; int a=wa[g], b=wb[g];
  // representatives for collapsed Z: first earlier wire with equal restriction
  ZS assigned=cover(w);                      // zero restriction
  for(int i=0;i<ZW;i++){u64 x=assigned.w[i]; while(x){int z=i*64+__builtin_ctzll(x); x&=x-1; rep[g][z]=-1;}}
  for(int u=0;u<g;u++){ ZS p=cover(w^wv[u]);
    for(int i=0;i<ZW;i++){ u64 x=p.w[i]&~assigned.w[i]; assigned.w[i]|=p.w[i];
      while(x){int z=i*64+__builtin_ctzll(x); x&=x-1; rep[g][z]=rep[u][z];}}}
  for(int i=0;i<ZW;i++){u64 x=DOM.w[i]&~C.w[i]; while(x){int z=i*64+__builtin_ctzll(x); x&=x-1;
    rep[g][z]=g; RF[k+1].nc[z]|=1u<<g;
    int ra=rep[a][z], rb=rep[b][z]; if(ra>=0) RF[k+1].rd[z]|=1u<<ra; if(rb>=0) RF[k+1].rd[z]|=1u<<rb;}}
}
static bool ruOK(int k1){
  const Frame&Fn=F[k1]; int W=n+k1; int r=S-k1;
  uint8_t u0[256]; memset(u0,0,sizeof u0);
  for(int u=0;u<W;u++) if(unusedW[u]){ ZS p=cover(wv[u]);
    for(int i=0;i<ZW;i++){u64 x=p.w[i]; while(x){int z=i*64+__builtin_ctzll(x); x&=x-1; u0[z]++;}}}
  for(int i=0;i<ZW;i++){u64 x=DOM.w[i]; while(x){int z=i*64+__builtin_ctzll(x); x&=x-1;
    int slack=bnd[z]-Fn.cnt[z]; int fc=(u0[z]+1)/2; if(fc>slack) return false;
    int tslack=tbnd[z]-Fn.cnt[z];
    int UZ=__builtin_popcount(RF[k1].nc[z]&~RF[k1].rd[z]);
    if(UZ-1 > r+tslack-2*fc) return false; }}
  return true;
}

// R6: every unused wire of the prefix (inputs and gates; the output is not yet placed)
// is read by some later gate.  If its restriction under Z is 0, that reader collapses
// under Z.  One gate reads at most two such wires, so at least ceil(u0_Z/2) future
// gates collapse under Z, where u0_Z = #unused wires with zero restriction under Z.
static bool futureOK(int k1){
  const Frame&Fn=F[k1];
  ZS s1,s2,s3; memset(&s1,0,sizeof s1); memset(&s2,0,sizeof s2); memset(&s3,0,sizeof s3);
  for(int i=0;i<ZW;i++){u64 x=DOM.w[i]; while(x){int z=i*64+__builtin_ctzll(x); x&=x-1;
    int sl=bnd[z]-Fn.cnt[z]; if(sl==1) zset(s1,z); else if(sl==2) zset(s2,z); else if(sl==3) zset(s3,z);}}
  u64 c0[ZW]={0},c1[ZW]={0},c2[ZW]={0};
  int W=n+k1;
  for(int u=0;u<W;u++) if(unusedW[u]){ ZS z=cover(wv[u]);
    for(int i=0;i<ZW;i++){ u64 a0=c0[i],a1=c1[i],a2=c2[i]; u64 add=z.w[i]&~(a0&a1&a2);
      u64 car0=a0&add; c0[i]=a0^add; u64 car1=a1&car0; c1[i]=a1^car0; c2[i]=a2^car1; } }
  for(int i=0;i<ZW;i++){ u64 ge1=c0[i]|c1[i]|c2[i], ge3=c2[i]|(c1[i]&c0[i]), ge5=c2[i]&(c1[i]|c0[i]), ge7=c2[i]&c1[i]&c0[i];
    if((Fn.K.w[i]&ge1)|(s1.w[i]&ge3)|(s2.w[i]&ge5)|(s3.w[i]&ge7)) return false; }
  return true;
}

static void leaf(){
  int out=n+S-1;
  if(!verifyCircuit(out)){ fprintf(stderr,"FATAL: found circuit fails truth-table verification\n"); printCircuit(stderr); exit(3);}
  nSol++; if(firstOnly) abortBase=true;
  vector<u64> vs(wv+n, wv+n+S); sort(vs.begin(),vs.end());
  string key((const char*)vs.data(), vs.size()*8);
  solSets.insert(key);
  if(nSol<=printMax){ printf("SOLUTION #%lld (verified on all %d inputs):\n",nSol,1<<n); printCircuit(stdout); fflush(stdout);}
}

// R9 (lookahead, consequence of R3/R4).  With 2 gates left the remaining gates are
// g = op(a,b) and T = op(g,c); every unread wire must be among {a,b,c}.  With 1 gate left
// after placing w, the last gate is op(w,c) and must read every unread wire.
// R10 (valid only when every input has collapse bound <= 2): no gate AND(x_a,x_b) of two
// inputs.  Under {a} it becomes 0, so it and its reader(s) and the other readers of x_a
// collapse; <= 2 forces x_a (and likewise x_b) to be read only by it.  Then the output
// depends on x_a,x_b only through x_a AND x_b, so output(e_a+e_c) = output(e_c) = 0 for
// c not in {a,b}, contradicting T(e_a+e_c) = 1.
// R12 (same validity): an OR(x_a,x_b) that is the only reader of both x_a and x_b, with
// both {a},{b} saturated (collapse count = bound, so no later gate may read x_a or x_b),
// makes the output depend on x_a,x_b only via x_a OR x_b: output(e_a+e_b)=output(e_a).
static bool NOAND=false;
static int finIn[8];
static bool LA=false, LA3=false; static int LA3MIN=1;
static inline bool fin(u64 g,u64 c){ return (g|c)==TGT || (g&c)==TGT; }
static inline bool okg(u64 g,u64 va,u64 vb){ return g!=0 && g!=TGT && g!=va && g!=vb; }
// is there g=op(a,b), T=op(g,c) reading every unread wire?
static bool complete2(int W){
  int L[48]; int nl=0; for(int u=0;u<W;u++) if(unusedW[u]) L[nl++]=u;
  if(nl>3 || nl==0) return nl!=0 ? false : false;
  if(nl==3){
    for(int t=0;t<3;t++){ int a=L[(t+1)%3], b=L[(t+2)%3]; u64 c=wv[L[t]], va=wv[a], vb=wv[b];
      u64 g=va&vb; if(okg(g,va,vb) && fin(g,c)) return true;
      g=va|vb; if(okg(g,va,vb) && fin(g,c)) return true; }
    return false;
  }
  if(nl==2){
    int u1=L[0], u2=L[1];
    { u64 va=wv[u1], vb=wv[u2];        // {a,b} = {u1,u2}, c free
      u64 g1=va&vb, g2=va|vb; bool o1=okg(g1,va,vb), o2=okg(g2,va,vb);
      for(int u=0;u<W;u++){ u64 c=wv[u]; if((o1&&fin(g1,c))||(o2&&fin(g2,c))) return true; } }
    for(int t=0;t<2;t++){ int x=t?u2:u1, y=t?u1:u2; u64 va=wv[x], c=wv[y];   // a=x, c=y, b free
      for(int b=0;b<W;b++){ if(b==x) continue; u64 vb=wv[b];
        u64 g=va&vb; if(okg(g,va,vb) && fin(g,c)) return true;
        g=va|vb; if(okg(g,va,vb) && fin(g,c)) return true; } }
    return false;
  }
  // nl==1: the single unread wire is a, b or c
  int u1=L[0];
  for(int b=1;b<W;b++) for(int a=0;a<b;a++){
    const u64 va=wv[a], vb=wv[b]; bool cov=(a==u1||b==u1);
    for(int op=0;op<2;op++){
      u64 g= op? (va|vb) : (va&vb);
      if(!okg(g,va,vb)) continue;
      if(cov){ for(int u=0;u<W;u++) if(fin(g,wv[u])) return true; }
      else if(fin(g,wv[u1])) return true;
    }
  }
  return false;
}

// three gates left: some g1=op(a,b) after which a 2-gate completion exists (covers all
// shapes: T=op(g1,op(c,d)), T=op(op(g1,c),d), T=op(g1,op(g1,c))).
static bool complete3(int W){
  int nl=0; for(int u=0;u<W;u++) if(unusedW[u]) nl++;
  if(nl>4 || nl==0) return false;
  if(nl<LA3MIN) return true;            // (cheaper, weaker: no check for few unread wires)
  for(int b=1;b<W;b++) for(int a=0;a<b;a++){
    int nn=nl-unusedW[a]-unusedW[b]+1; if(nn>3) continue;
    const u64 va=wv[a], vb=wv[b];
    for(int op=0;op<2;op++){
      u64 g= op? (va|vb) : (va&vb);
      if(g==0 || g==TGT || g==va || g==vb) continue;
      bool ua=unusedW[a], ub=unusedW[b]; wv[W]=g; unusedW[a]=unusedW[b]=false; unusedW[W]=true;
      bool f=complete2(W+1);
      unusedW[a]=ua; unusedW[b]=ub; unusedW[W]=false;
      if(f) return true;
    }
  }
  return false;
}

static void dfs(int k){
  int W=n+k; int r=S-k;            // r = gates still to place, including this one
  u64 thr[48]; thr[W-1]=0;
  for(int b=W-2;b>=0;b--) thr[b]=max<u64>(thr[b+1], (b+1>=n)? wv[b+1] : (u64)0);
  const bool last=(r==1);
  const ZS K=F[k].K;
  int m1=n,m2=n; for(int i=0;i<n;i++) if(unusedW[i]){ if(m1==n) m1=i; else if(m2==n) m2=i; }
  for(int b=W-1;b>=1 && !abortBase;b--){
    const u64 vb=wv[b], t=thr[b];
    for(int a=0;a<b;a++){
      const u64 va=wv[a];
      for(int op=0;op<2;op++){
        const u64 w= op? (va|vb) : (va&vb);
        if(w<=t) continue;                                  // R2 ordering (also w != 0)
        if(NOAND && op==0 && b<n) continue;                 // R10
        if(SYMU && !liftMode){                               // R7' unread inputs used in index order
          bool ra=(a<n && unusedW[a]), rb=(b<n && unusedW[b]);
          if(ra && rb){ if(!(a==m1 && b==m2)) continue; }
          else if(ra){ if(a!=m1) continue; }
          else if(rb){ if(b!=m1) continue; }
        }
        if(last){ if(w!=TGT) continue; } else if(w==TGT) continue;   // R4 output last
        int newU=U-unusedW[a]-unusedW[b]+1;                  // R3 usage
        if(newU-1 > r-1) continue;
        if(last && newU!=1) continue;
        bool dup=false; for(int u=0;u<W;u++) if(wv[u]==w){dup=true;break;}   // R1 distinct
        if(dup) continue;
        int vi=-1; bool nonc=true;
        if(liftMode){                                        // L1 lift filter
          u64 rr=rho(w);
          for(int q=0;q<(int)V.size();q++) if(V[q]==rr){vi=q;break;}
          if(vi>=0 && !vUsed[vi]) nonc=true;
          else{
            bool isIn=(rr==0); for(int i=0;i<n-LT && !isIn;i++) if(INPm[i]==rr) isIn=true;
            if(vi<0 && !isIn) continue;
            nonc=false; vi=-1;
            if(cc>=liftC) continue;
          }
        }
        if(LA && r==2){                                      // R9 one gate after this one
          bool f=false;
          if(newU==2){ int o=-1; for(int u=0;u<W;u++) if(unusedW[u] && u!=a && u!=b){o=u;break;}
            if(o>=0){ u64 c=wv[o]; f=((w|c)==TGT)||((w&c)==TGT);} }
          else { for(int u=0;u<W && !f;u++){ u64 c=wv[u]; f=((w|c)==TGT)||((w&c)==TGT);} }
          if(!f) continue;
        }
        if(LA && r==3){                                      // R9: two gates after this one
          wv[W]=w; bool ua=unusedW[a], ub=unusedW[b]; unusedW[a]=unusedW[b]=false; unusedW[W]=true;
          bool f=complete2(W+1);
          unusedW[a]=ua; unusedW[b]=ub; unusedW[W]=false;
          if(!f) continue;
        }
        // R5 gate-elimination collapse bound (exact collapse sets)
        ZS C=cover(w);
        if(zinter(C,K)) continue;
        bool bad=false;
        { ZS p=cover(w^va); if(zinter(p,K)) continue; zorEq(C,p);
          p=cover(w^vb); if(zinter(p,K)) continue; zorEq(C,p); }
        for(int u=0;u<W;u++){ if(u==a||u==b) continue; ZS p=cover(w^wv[u]); if(zinter(p,K)){bad=true;break;} zorEq(C,p);}
        if(bad) continue;
        // push
        int g=W; wv[g]=w; wa[g]=a; wb[g]=b; wop[g]=op;
        bool ua=unusedW[a], ub=unusedW[b]; int oldU=U;
        unusedW[a]=unusedW[b]=false; unusedW[g]=true; U=newU;
        Frame&Fn=F[k+1]; memcpy(Fn.cnt,F[k].cnt,256); Fn.K=K;
        for(int i=0;i<ZW;i++){u64 x=C.w[i]; while(x){int z=i*64+__builtin_ctzll(x); x&=x-1; if(++Fn.cnt[z]>=bnd[z]) zset(Fn.K,z);}}
        if(liftMode){ if(nonc) vUsed[vi]=true; else cc++; }
        bool ok=true;
        if(k+1<=D_canon) ok=canonOK(k+1);   // lift mode: only permutations of the zeroed inputs
        if(ok && FUTZ && k+1<S) ok=futureOK(k+1);
        if(ok && RUSE && k+1<S){ ruPush(k,g,C); ok=ruOK(k+1); }
        if(ok && LA3 && S-(k+1)==3) ok=complete3(W+1);
        if(ok){
          nodes[k+1]++; totalNodes++;
          if((totalNodes & ((1LL<<27)-1))==0){
            double el=chrono::duration<double>(chrono::steady_clock::now()-T0).count();
            fprintf(stderr,"[progress] nodes=%lld t=%.0fs splitCtr=%lld sol=%lld\n",totalNodes,el,splitCtr,nSol);}
          if(k+1==S) leaf();
          else if(k+1==maxDepth){}
          else{
            bool go=true;
            if(k+1==splitDepth){ go = (splitCtr % NW)==WID; splitCtr++; }
            if(go) dfs(k+1);
          }
        }
        if(liftMode){ if(nonc) vUsed[vi]=false; else cc--; }
        unusedW[a]=ua; unusedW[b]=ub; unusedW[g]=false; U=oldU;
      }
    }
  }
}

static void initState(){ ruInit();
  for(int i=0;i<n;i++){wv[i]=INP[i]; unusedW[i]=true;}
  U=n; memset(F[0].cnt,0,256); memset(&F[0].K,0,sizeof(ZS));
  for(int z=0;z<(1<<n);z++) if(bnd[z]<=0 && bnd[z]<1000){ zset(F[0].K,z);}  // bnd only finite on DOM
  memset(nodes,0,sizeof nodes);
}

static void parseM(const char*s){ int i=0; const char*p=s; while(*p){ Mtab[i++]=atoi(p); while(*p && *p!=',') p++; if(*p==',') p++; } }

static vector<vector<u64>> readSets(const char*fn){
  vector<vector<u64>> out; FILE*f=fopen(fn,"r"); if(!f){perror(fn); exit(2);}
  char line[4096];
  while(fgets(line,sizeof line,f)){ if(line[0]=='#'||line[0]=='\n') continue; vector<u64> v; char*p=line; char*e;
    while(true){ unsigned long long x=strtoull(p,&e,16); if(e==p) break; v.push_back(x); p=e; }
    if(!v.empty()) out.push_back(v);}
  fclose(f); return out;
}
static void writeSets(const char*fn,const vector<vector<u64>>&sets){
  FILE*f=fopen(fn,"w"); for(auto&v:sets){ for(size_t i=0;i<v.size();i++) fprintf(f,"%s%llx",i?" ":"",(unsigned long long)v[i]); fprintf(f,"\n");} fclose(f);
}

// --------------------------------------------------------------- canonical form
// Canonical form of a set of vectors under S_n: minimum, over the permutations that
// respect a refined vertex invariant ordering, of the sorted image list.
static vector<u64> canonSet(const vector<u64>&G){
  int m=G.size();
  u64 inv[8];
  for(int i=0;i<n;i++){ vector<u64> keys;
    for(int q=0;q<m;q++){ u64 g=G[q]; int deg=0; for(int j=0;j<n;j++) if(j!=i && ((g>>pbit[i][j])&1)) deg++;
      keys.push_back(((u64)__builtin_popcountll(g)<<16)|(((g>>sbit[i])&1)<<8)|deg);}
    sort(keys.begin(),keys.end()); u64 h=1469598103934665603ULL; for(u64 x:keys){h^=x; h*=1099511628211ULL;} inv[i]=h;}
  for(int round=0;round<2;round++){ u64 ni[8];
    for(int i=0;i<n;i++){ vector<u64> keys;
      for(int j=0;j<n;j++) if(j!=i){ int c=0; for(int q=0;q<m;q++) if((G[q]>>pbit[i][j])&1) c++; keys.push_back(inv[j]*31+c);}
      sort(keys.begin(),keys.end()); u64 h=inv[i]; for(u64 x:keys){h^=x; h*=1099511628211ULL; h^=h>>29;} ni[i]=h;}
    memcpy(inv,ni,sizeof inv);}
  // classes
  vector<int> order(n); iota(order.begin(),order.end(),0);
  sort(order.begin(),order.end(),[&](int x,int y){return inv[x]<inv[y];});
  vector<pair<int,int>> blocks; // [start,end)
  for(int s=0;s<n;){int e=s; while(e<n && inv[order[e]]==inv[order[s]]) e++; blocks.push_back({s,e}); s=e;}
  // enumerate: within each block, all orders
  vector<int> cur=order; vector<u64> best; bool have=false;
  function<void(int)> rec=[&](int bi){
    if(bi==(int)blocks.size()){ int pi[8]; for(int pos=0;pos<n;pos++) pi[cur[pos]]=pos;
      vector<u64> img(m); for(int q=0;q<m;q++) img[q]=mapVecPi(pi,G[q]); sort(img.begin(),img.end());
      if(!have || img<best){best=img; have=true;} return; }
    int s=blocks[bi].first, e=blocks[bi].second;
    sort(cur.begin()+s,cur.begin()+e);
    do{ rec(bi+1);} while(next_permutation(cur.begin()+s,cur.begin()+e));
  };
  rec(0);
  return best;
}

int main(int argc,char**argv){
  if(argc<2){fprintf(stderr,"usage: see source\n"); return 1;}
  string mode=argv[1];
  int nn=0; const char*outFile=nullptr; const char*baseFile=nullptr; const char*inFile=nullptr;
  for(int i=2;i<argc;i++){ string a=argv[i];
    auto nxt=[&](){ if(i+1>=argc){fprintf(stderr,"missing arg\n"); exit(1);} return argv[++i]; };
    if(a=="-n") nn=atoi(nxt()); else if(a=="-s") S=atoi(nxt()); else if(a=="-M") parseM(nxt());
    else if(a=="-D") D_canon=atoi(nxt()); else if(a=="-split") splitDepth=atoi(nxt());
    else if(a=="-W") NW=atoi(nxt()); else if(a=="-w") WID=atoi(nxt());
    else if(a=="-o") outFile=nxt(); else if(a=="-base") baseFile=nxt(); else if(a=="-c") liftC=atoi(nxt());
    else if(a=="-in") inFile=nxt(); else if(a=="-print") printMax=atoi(nxt());
    else if(a=="-cap1") CAP1=atoi(nxt()); else if(a=="-cap"){ const char*q=nxt(); int m=atoi(q); const char*c=strchr(q,':'); CAPv[m]=atoi(c+1);} else if(a=="-t") LT=atoi(nxt()); else if(a=="-fz") FUTZ=true; else if(a=="-first") firstOnly=true; else if(a=="-symu") SYMU=true; else if(a=="-ru") RUSE=true; else if(a=="-la") LA=true; else if(a=="-noand") NOAND=true; else if(a=="-la3") LA3=true; else if(a=="-la3min") LA3MIN=atoi(nxt()); else if(a=="-maxdepth") maxDepth=atoi(nxt()); else if(a=="-maxbases") maxBases=atoll(nxt());
    else {fprintf(stderr,"unknown arg %s\n",a.c_str()); return 1;}
  }
  setupPoints(nn);
  T0=chrono::steady_clock::now();
  if(mode=="canon"){
    auto sets=readSets(inFile); set<vector<u64>> uniq;
    for(auto&g:sets) uniq.insert(canonSet(g));
    vector<vector<u64>> out(uniq.begin(),uniq.end()); writeSets(outFile,out);
    printf("canon: n=%d read %zu sets -> %zu S_%d-classes\n",n,sets.size(),out.size(),n); return 0;
  }
  if(mode=="checksets"){
    // (1) every set is the value set of a genuine T_2^n circuit with |set| gates:
    //     greedy closure from the inputs, each element = AND/OR of two distinct
    //     available wires, target included, all distinct, none an input or 0;
    // (2) brute-force canonical form over all n! permutations; number of classes.
    setupPerms();
    auto sets=readSets(inFile); set<vector<u64>> bf; long long bad=0;
    for(auto&G:sets){
      bool ok=true; set<u64> seen; for(u64 g:G){ if(g==0||seen.count(g)) ok=false; seen.insert(g); for(int i=0;i<n;i++) if(g==INP[i]) ok=false; }
      if(!seen.count(TGT)) ok=false;
      vector<u64> avail(INP,INP+n); vector<bool> done(G.size(),false); size_t nd=0; bool prog=true;
      while(prog){ prog=false; for(size_t q=0;q<G.size();q++) if(!done[q]){ bool f=false;
          for(size_t x=0;x<avail.size()&&!f;x++) for(size_t y=x+1;y<avail.size()&&!f;y++) if((avail[x]&avail[y])==G[q]||(avail[x]|avail[y])==G[q]) f=true;
          if(f){done[q]=true; avail.push_back(G[q]); nd++; prog=true;} } }
      if(nd!=G.size()) ok=false;
      if(!ok) bad++;
      vector<u64> best; for(size_t p=0;p<perms.size();p++){ vector<u64> img(G.size()); for(size_t q=0;q<G.size();q++) img[q]=mapVecP(p,G[q]); sort(img.begin(),img.end()); if(p==0||img<best) best=img; }
      bf.insert(best);
    }
    printf("checksets: n=%d %zu sets, invalid=%lld, brute-force S_%d classes=%zu\n",n,sets.size(),bad,n,bf.size());
    return 0;
  }
  if(mode=="profile"){
    // for each set: collapse count under zeroing each single variable (order independent)
    auto sets=readSets(inFile); map<string,long long> hist; FILE*f=outFile?fopen(outFile,"w"):nullptr;
    for(auto&G:sets){ string prof;
      int cmax=0; vector<int> cs;
      for(int i=0;i<n;i++){ u64 mask=0; for(int b=0;b<NPTS;b++) if(ptA[b]!=i && ptB[b]!=i) mask|=1ULL<<b;
        set<u64> forbid; forbid.insert(0); for(int j=0;j<n;j++) forbid.insert(INP[j]&mask);
        set<u64> vals; for(u64 g:G){u64 x=g&mask; if(!forbid.count(x)) vals.insert(x);}
        int c=(int)G.size()-(int)vals.size(); cs.push_back(c); cmax=max(cmax,c);}
      vector<int> sc=cs; sort(sc.begin(),sc.end()); for(int c:sc) prof+=to_string(c);
      // max collapse count over |Z| = 1,2,3 (exact, order independent)
      int mz[4]={0,0,0,0};
      for(int z=1;z<(1<<n);z++){ int pc=__builtin_popcount(z); if(pc>3) continue;
        u64 mask=0; for(int b=0;b<NPTS;b++){ bool hit=((z>>ptA[b])&1) || (ptB[b]>=0 && ((z>>ptB[b])&1)); if(!hit) mask|=1ULL<<b; }
        set<u64> forbid; forbid.insert(0); for(int j=0;j<n;j++) forbid.insert(INP[j]&mask);
        set<u64> vals; for(u64 g:G){u64 x=g&mask; if(!forbid.count(x)) vals.insert(x);}
        mz[pc]=max(mz[pc],(int)G.size()-(int)vals.size()); }
      prof+=" maxZ1="+to_string(mz[1])+" maxZ2="+to_string(mz[2])+" maxZ3="+to_string(mz[3]);
      hist[prof]++;
      if(f){ for(size_t i=0;i<G.size();i++) fprintf(f,"%s%llx",i?" ":"",(unsigned long long)G[i]); fprintf(f," # max=%d prof=",cmax); for(int c:cs) fprintf(f,"%d",c); fprintf(f,"\n"); }
    }
    if(f) fclose(f);
    printf("profile: n=%d %zu sets; histogram of sorted single-variable collapse profiles:\n",n,sets.size());
    for(auto&kv:hist) printf("  %s : %lld\n",kv.first.c_str(),kv.second);
    return 0;
  }
  bool neg=setupZ();
  if(NOAND) for(int i=0;i<n;i++) if(bnd[1<<i]>2){ fprintf(stderr,"-noand requires singleton bounds <= 2\n"); return 1; }
  printf("mode=%s n=%d s=%d M=[",mode.c_str(),n,S); for(int m=2;m<n;m++) printf("%s%d",m>2?",":"",Mtab[m]); printf("] t=%d caps=%d,%d,%d,%d D=%d split=%d W=%d w=%d cap1=%d la=%d fz=%d\n",LT,CAPv[1],CAPv[2],CAPv[3],CAPv[4],D_canon,splitDepth,NW,WID,CAP1,(int)LA,(int)FUTZ);
  if(neg){ printf("RESULT: UNSAT trivially (gate-elimination bound s-M(n-|Z|) < 0 for some Z)\n"); return 0; }
  if(mode=="direct"){
    if(n<=7 || D_canon>0) setupPerms();
    initState(); dfs(0);
  } else if(mode=="lift"){
    liftMode=true; NPAIRm=(n-LT)*(n-LT-1)/2;
    if(D_canon>0){ // R7L: symmetry among the zeroed inputs n-LT..n-1 (they are interchangeable in the lift)
      setupPerms(); permIdx.clear();
      for(size_t q=1;q<perms.size();q++){ bool fix=true; for(int i=0;i<n-LT;i++) if(perms[q][i]!=i) fix=false; if(fix) permIdx.push_back(q); }
      fprintf(stderr,"lift symmetry: %zu non-identity permutations of the zeroed inputs\n",permIdx.size()); }
    for(int i=0;i<n-LT;i++) INPm[i]=rho(INP[i]);
    auto bases=readSets(baseFile);
    long long tot[48]={0}; long long liftedSets=0;
    long long handled=0;
    for(size_t bi=0;bi<bases.size();bi++){
      if(maxBases>=0 && (long long)bi>=maxBases) break;
      if((long long)(bi%NW)!=WID) continue;
      if(handled%500==0){ double el=chrono::duration<double>(chrono::steady_clock::now()-T0).count();
        fprintf(stderr,"[lift] base %zu handled=%lld t=%.0fs sol=%lld\n",bi,handled,el,nSol);}
      handled++;
      V=bases[bi]; if((int)V.size()!=S-liftC){fprintf(stderr,"base set size %zu != s-c\n",V.size()); return 1;}
      memset(vUsed,0,sizeof vUsed); cc=0;
      initState(); abortBase=false; long long before=nSol; dfs(0);
      for(int d=0;d<=S;d++) tot[d]+=nodes[d];
      if(nSol>before) liftedSets++;
    }
    memcpy(nodes,tot,sizeof tot);
    printf("lift: bases handled by this worker: %lld of %zu; bases that lifted: %lld\n",handled,bases.size(),liftedSets);
  } else { fprintf(stderr,"unknown mode\n"); return 1; }
  double el=chrono::duration<double>(chrono::steady_clock::now()-T0).count();
  long long tn=0; for(int d=0;d<=S;d++) tn+=nodes[d];
  printf("nodes per depth:"); for(int d=1;d<=S;d++) printf(" %lld",nodes[d]); printf("\n");
  printf("total nodes=%lld time=%.2fs solutions(circuits)=%lld distinct value sets=%zu\n",tn,el,nSol,solSets.size());
  printf("RESULT: %s\n", nSol? "SAT":"UNSAT");
  if(outFile){ vector<vector<u64>> out; for(auto&k:solSets){ vector<u64> v(S); memcpy(v.data(),k.data(),S*8); out.push_back(v);} sort(out.begin(),out.end()); writeSets(outFile,out);}
  return 0;
}
