// r=2, A=d+1, column n=d+3. good count via line-union per (c1,theta2).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int q,n,d; int dom[16];
int md(long x){x%=q;if(x<0)x+=q;return (int)x;}
int iv[64];
int f[4][16];
int E[64][4][2]; int Ua[64],Ub[64],nU;
// interpolate row on T (all points except a,b), evaluate at a and b
void build(){
  nU=0;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
    Ua[nU]=a;Ub[nU]=b;
    for(int k=0;k<4;k++){
      for(int s=0;s<2;s++){int x=s?b:a; long val=0;
        // Lagrange over T
        for(int j=0;j<n;j++){if(j==a||j==b)continue; long num=1,den=1;
          for(int l=0;l<n;l++){if(l==a||l==b||l==j)continue; num=num*md(dom[x]-dom[l])%q; den=den*md(dom[j]-dom[l])%q;}
          val=md(val+(long)f[k][j]*num%q*iv[den]);}
        E[nU][k][s]=md(f[k][x]-val);}
    }
    nU++;
  }
}
long good(){
  long cnt=0;
  for(int t1=0;t1<q;t1++)for(int a1=0;a1<q;a1++)for(int b1=0;b1<q;b1++){
    // R0,R1 per U per side
    static int R0[64][2],R1[64][2];
    for(int u=0;u<nU;u++)for(int s=0;s<2;s++){int x=dom[s?Ub[u]:Ua[u]]; long L=md(a1+(long)b1*x);
      R0[u][s]=md(E[u][1][s]+L*md(E[u][0][s]+(long)t1*E[u][1][s]));
      R1[u][s]=md(E[u][3][s]+L*md(E[u][2][s]+(long)t1*E[u][3][s]));}
    for(int t2=0;t2<q;t2++){
      uint64_t mask=0; int full=0;
      for(int u=0;u<nU&&!full;u++){
        int cons=0,ok=1;int xs[2],vs[2];
        for(int s=0;s<2;s++){int D=md(R0[u][s]+(long)t2*R1[u][s]);
          if(D){xs[cons]=dom[s?Ub[u]:Ua[u]];vs[cons]=md(-(long)R1[u][s]*iv[D]);cons++;}
          else if(R1[u][s]){ok=0;}}
        if(!ok)continue;
        if(cons==0){full=1;break;}
        if(cons==1){ // lines with L(x)=v: alpha = v - beta x
          for(int be=0;be<q;be++){int al=md(vs[0]-(long)be*xs[0]);mask|=1ULL<<(al*q+be);} }
        else { int be=md((long)(vs[1]-vs[0])*iv[md(xs[1]-xs[0])]); int al=md(vs[0]-(long)be*xs[0]); mask|=1ULL<<(al*q+be);}
      }
      cnt+= full? q*q : __builtin_popcountll(mask);
    }
  }
  return cnt;
}
int main(int argc,char**argv){
  q=atoi(argv[1]);d=atoi(argv[2]);n=d+3;int mode=atoi(argv[3]);
  for(int i=0;i<n;i++)dom[i]=i; for(int a=1;a<q;a++)for(int b=1;b<q;b++)if(a*b%q==1)iv[a]=b;
  long tot=1;for(int i=0;i<6;i++)tot*=q;
  if(mode==0){ // explicit f
    for(int k=0;k<4;k++)for(int i=0;i<n;i++)f[k][i]=atoi(argv[4+k*n+i]);
    build(); long g=good(); printf("good %ld exc %ld / %ld\n",g,tot-g,tot); return 0;}
  // exhaustive over f supported on points 0,1 (8 values), modulo overall scaling (first nonzero =1)
  long best=tot+1; int bestv[8];
  long N=1;for(int i=0;i<8;i++)N*=q;
  for(long code=0;code<N;code++){int v[8];long c=code;int fnz=-1;for(int i=0;i<8;i++){v[i]=c%q;c/=q;if(fnz<0&&v[i])fnz=i;}
    if(fnz<0||v[fnz]!=1)continue;
    memset(f,0,sizeof(f));for(int k=0;k<4;k++){f[k][0]=v[2*k];f[k][1]=v[2*k+1];}
    build(); long g=good(); if(g<best){best=g;memcpy(bestv,v,sizeof(v));}
  }
  printf("q=%d d=%d n=%d min good %ld => max exc %ld / %ld ; f:",q,d,n,best,tot-best,tot);
  for(int i=0;i<8;i++)printf(" %d",bestv[i]);printf("\n");
}
