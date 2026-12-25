// Independent verification of Proposition 12 with 2-D Taylor models (polynomial + uniform error) in long double.
// Only IEEE + - * / is assumed (u=2^-64); all transcendental constants come from Arb via data.txt.
#include <cstdio>
#include <cmath>
#include <vector>
#include <cstdlib>
#include <array>
#include <cassert>
#include <algorithm>
#include <cfloat>
static_assert(LDBL_MANT_DIG>=64,"needs the 80-bit long double of x86");
using namespace std;typedef long double L;const int D=15,Z=D+1;const L U=5.5e-20L,BL=1e-18L,G=1+1e-12L;
struct M{L c[Z][Z];L e;int dx,dy;M(L v=0){for(auto&r:c)for(L&x:r)x=0;c[0][0]=v;e=0;dx=dy=0;}
 L l1()const{L s=0;for(int i=0;i<=dx;i++)for(int j=0;j<=dy;j++)s+=fabsl(c[i][j]);return s*G;}
 L sup()const{return(l1()+e)*G;}};
M operator+(const M&a,const M&b){M r;r.dx=max(a.dx,b.dx);r.dy=max(a.dy,b.dy);for(int i=0;i<=r.dx;i++)for(int j=0;j<=r.dy;j++)r.c[i][j]=a.c[i][j]+b.c[i][j];r.e=(a.e+b.e+U*(a.l1()+b.l1()))*G;return r;}
M operator*(const M&a,L k){M r=a;for(int i=0;i<=a.dx;i++)for(int j=0;j<=a.dy;j++)r.c[i][j]*=k;r.e=(a.e+2*U*a.l1())*fabsl(k)*G;return r;}
M operator-(const M&a,const M&b){return a+b*(-1);}
M operator*(const M&a,const M&b){M r;r.dx=min(D,a.dx+b.dx);r.dy=min(D,a.dy+b.dy);L t=0;
 for(int i=0;i<=a.dx;i++)for(int j=0;j<=a.dy;j++){L p=a.c[i][j];if(p==0)continue;for(int k=0;k<=b.dx;k++)for(int l=0;l<=b.dy;l++){L q=p*b.c[k][l];if(i+k<=D&&j+l<=D)r.c[i+k][j+l]+=q;else t+=fabsl(q);}}
 L A=a.l1(),B=b.l1();r.e=(a.e*(B+b.e)+A*b.e+t+(min((a.dx+1)*(a.dy+1),(b.dx+1)*(b.dy+1))+3)*U*A*B)*G;return r;}
M inv(const M&p){M r(1/p.c[0][0]);for(int i=0;i<5;i++)r=r*(M(2)-p*r);r.e=0;M d=M(1)-p*r;L s=d.sup();assert(s<.5L);r.e=r.l1()*s/(1-s)*G;return r;}
// reciprocal needs p!=0 on the cell: guaranteed since |1-p r|<1
M inty(const M&a){/*int_{-1}^y dy*/M r;r.dx=a.dx;r.dy=min(D,a.dy+1);L t=0;for(int i=0;i<=a.dx;i++)for(int j=0;j<=a.dy;j++){L q=a.c[i][j]/(j+1);if(j+1<=D)r.c[i][j+1]+=q;else t+=fabsl(q);r.c[i][0]-=(j%2?q:-q);}
 r.e=(2*a.e+2*t+60*U*a.l1())*G;return r;}
M intx(const M&a){M r;r.dy=a.dy;r.dx=min(D,a.dx+1);L t=0;for(int i=0;i<=a.dx;i++)for(int j=0;j<=a.dy;j++){L q=a.c[i][j]/(i+1);if(i+1<=D)r.c[i+1][j]+=q;else t+=fabsl(q);r.c[0][j]-=(i%2?q:-q);}r.e=(2*a.e+2*t+60*U*a.l1())*G;return r;}
M aty(const M&a,L y){M r;r.dx=a.dx;for(int i=0;i<=a.dx;i++)for(int j=0;j<=a.dy;j++)r.c[i][0]+=(y<0&&j%2)?-a.c[i][j]:a.c[i][j];r.e=(a.e+40*U*a.l1())*G;return r;}
M atx(const M&a,L x){M r;r.dy=a.dy;for(int i=0;i<=a.dx;i++)for(int j=0;j<=a.dy;j++)r.c[0][j]+=(x<0&&i%2)?-a.c[i][j]:a.c[i][j];r.e=(a.e+40*U*a.l1())*G;return r;}
M ex(L al,bool X){M r;L t=1;int n=0;for(;n<=D;n++){(X?r.c[n][0]:r.c[0][n])=t;t=t*al/(n+1);}(X?r.dx:r.dy)=D;r.e=fabsl(t)*4+BL*4;return r;} // |al|<1 
void cs(L b,M&c,M&s){c=M();s=M();L t=1;for(int n=0;n<=D;n++){int q=n%4;(n%2?s:c).c[0][n]=(q>1?-t:t);t=t*b/(n+1);}c.dy=s.dy=D;c.e=s.e=fabsl(t)*4+BL*4;}
int ns,nt,i0,sub;L HP,h;vector<L> sk,tk,ems,e2,em2,sn,cn,tc;vector<vector<L>>c1,c2;L e2a,e2b;
L rd(FILE*f){char b[200];assert(fscanf(f,"%199s",b)==1);return strtold(b,0);}
// Bezier net of element (e,k), uncertainty eta of every coefficient
typedef vector<vector<L>> V;
static void lin(const L*in,L H0,L Hm,L Hp,bool first,bool last,L*o){ /*in: c[2i],c[2i+1],c[2i+2],c[2i+3]*/
 o[0]=first?in[0]:(in[0]*H0+in[1]*Hm)/(H0+Hm);o[1]=in[1];o[2]=in[2];o[3]=last?in[3]:(in[2]*Hp+in[3]*H0)/(H0+Hp);}
void bez(const V&c,int e,int k,L B[4][4]){L t[4][4];auto H=[](const vector<L>&g,int i){return i<0||i+1>=(int)g.size()?0:g[i+1]-g[i];};
 for(int a=0;a<4;a++)lin(&c[2*e+a][2*k],H(tk,k),H(tk,k-1),H(tk,k+1),k==0,k==nt-1,t[a]);
 for(int q=0;q<4;q++){L in[4]={t[0][q],t[1][q],t[2][q],t[3][q]},o[4];lin(in,H(sk,e),H(sk,e-1),H(sk,e+1),e==0,e==ns-1,o);for(int a=0;a<4;a++)B[a][q]=o[a];}}
// monomial model of d^a/dx^a d^b/dy^b (local [0,1] vars) on subcell; x01=(xc+hx*x)
M model(const L B[4][4],int a,int b,L xc,L yc,L hw,L et){
 // forward-difference derivative nets
 L P[4][4];for(int i=0;i<4;i++)for(int j=0;j<4;j++)P[i][j]=B[i][j];
 for(int q=0;q<a;q++)for(int i=0;i<3-q;i++)for(int j=0;j<4;j++)P[i][j]=(P[i+1][j]-P[i][j])*(3-q);
 for(int q=0;q<b;q++)for(int j=0;j<3-q;j++)for(int i=0;i<4-a;i++)P[i][j]=(P[i][j+1]-P[i][j])*(3-q);
 M X(xc),X1(1-xc),Y(yc),Y1(1-yc);X.dx=X1.dx=1;X.c[1][0]=hw;X1.c[1][0]=-hw;Y.dy=Y1.dy=1;Y.c[0][1]=hw;Y1.c[0][1]=-hw;X.e=X1.e=Y.e=Y1.e=2.5e-19L;
 // de Casteljau in models
 int n=3-a,m=3-b;vector<M> r(n+1);for(int i=0;i<=n;i++){vector<M> w;for(int j=0;j<=m;j++)w.push_back(M(P[i][j]));for(int l=m;l>0;l--)for(int j=0;j<l;j++)w[j]=w[j]*Y1+w[j+1]*Y;r[i]=w[0];}
 for(int l=n;l>0;l--)for(int i=0;i<l;i++)r[i]=r[i]*X1+r[i+1]*X;
 r[0].e+=et*pow(6,a+b)*1.01L;return r[0];} // coefficient error et: value<=et, each derivative on [0,1] multiplies by <=6
struct Cell{M f1,g1,f2,g2,j,js;};
struct Res{L mid,rad;};
int IA;
Res run(L eps,L epsrad,bool fin,L*out,double lam){
 V d=c2;d[IA].back()+=eps;L H0=sk[1]-sk[0];for(size_t q=0;q<d[1].size();q++)d[1][q]=d[0][q]+(d[0][q]+h)*H0/3;
 int NT=nt*sub;L pi2=1/HP;M Q0;L rA[2]={0,0},rE[2]={0,0};L Jmin=9,Jdev=0,Tsm=0,emax=0;
 auto dens=[&](const M&f,const M&g,const M&J,const M&Ji,const M&ai,const M&a,const M&k2,const M&k2i,const M&Ts){M w=f*ai-g*Ts*Ji;M z=g*a;return w*w*k2*J+z*z*k2i*Ji-M(1);};
 auto integ=[&](const M&p,L w,int i){L s=0,ab=0;for(int a=0;a<=p.dx;a+=2)for(int b=0;b<=p.dy;b+=2){L q=p.c[a][b]*4/((a+1)*(b+1));s+=q;ab+=fabsl(q);}rA[i]+=s*w;rE[i]+=(4*p.e+100*U*ab+BL*ab)*w*G+U*fabsl(rA[i])*4;};
 for(int e=0;e<ns;e++){L ds=sk[e+1]-sk[e],hs=ds/(2*sub);
  vector<array<array<L,4>,4>> dummy;
  for(int js=0;js<sub;js++){int E=e*sub+js;vector<Cell> c(NT);
   M qm=ex(-hs,true)*ems[E];qm.e+=BL*ems[E]*4; // e^{-s}
   for(int k=0;k<nt;k++){L B1[4][4],B2[4][4];bez(c1,e,k,B1);bez(d,e,k,B2);
    // coefficient errors: rounding (interpolated knots, differences) <=1e-18*max|B|; eps uncertainty only where row IA, last column enters
    L m1=0,m2=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++){m1=max(m1,fabsl(B1[i][j]));m2=max(m2,fabsl(B2[i][j]));}
    L et1=1e-18L*m1,et2=1e-18L*(m2+(e==0?2:0))+((k==nt-1&&2*e<=IA&&IA<=2*e+3)?epsrad:0);L dt=tk[k+1]-tk[k];
    for(int jt=0;jt<sub;jt++){int K=k*sub+jt;L xc=(2*js+1)/(L)(2*sub),yc=(2*jt+1)/(L)(2*sub),hw=1/(L)(2*sub);
     auto Mo=[&](bool w,int a,int b){M m=model(w?B2:B1,a,b,xc,yc,hw,w?et2:et1);L sc=1;for(int i=0;i<a;i++)sc/=ds;for(int i=0;i<b;i++)sc/=(dt*HP);m=m*sc;m.e+=20*U*m.l1();return m;};
     M C,S;cs(dt*HP*hw,C,S);M sn_=C*sn[K]+S*cn[K],cs_=C*cn[K]-S*sn[K];sn_.e+=4*BL;cs_.e+=4*BL;
     M Us=Mo(0,1,0),Ut=Mo(0,0,1),Ws=Mo(1,1,0),Wt=Mo(1,0,1);
     Cell&z=c[K];z.f1=sn_+Mo(0,0,0)+Us;z.g1=cs_+Ut;z.f2=qm*Ws-cs_;z.g2=sn_+qm*Wt;
     z.j=z.f1*z.g2-z.g1*z.f2-M(1);
     M f1s=Us+Mo(0,2,0),g1s=Mo(0,1,1),f2s=qm*(Mo(1,2,0)-Ws),g2s=qm*(Mo(1,1,1)-Wt);
     z.js=f1s*z.g2+z.f1*g2s-g1s*z.f2-z.g1*f2s;
     L c0=z.j.c[0][0];Jmin=min(Jmin,1+c0-(z.j.l1()-fabsl(c0))-z.j.e);Jdev=max(Jdev,z.j.sup());}}
   // theta integrals
   vector<M> I(NT+1),Ks(NT+1);vector<L> ht(NT);
   for(int K=0;K<NT;K++){int k=K/sub;ht[K]=(tk[k+1]-tk[k])*HP/(2*sub);I[K+1]=I[K]+aty(inty(c[K].j)*ht[K],1);Ks[K+1]=Ks[K]+aty(inty(c[K].js)*ht[K],1);}
   M a1=I[NT]*pi2,as=Ks[NT]*pi2;
   if(E==0){ // tip s<=s0: slice at x=-1, kappa^2=a0, Ts=0, weight e^{2 s0}/2
    M a0=atx(a1,-1);Q0=a0*e2a;Q0.e+=BL*4*Q0.l1();M a=M(1)+a0,ai=inv(a);
    if(fin)for(int K=0;K<NT;K++){M J=M(1)+atx(c[K].j,-1),Ji=inv(J);for(int i=0;i<2;i++){M p=dens(atx(i?c[K].f2:c[K].f1,-1),atx(i?c[K].g2:c[K].g1,-1),J,Ji,ai,a,a,ai,M(0));integ(p,e2a/2*ht[K]/2,i);}}}
   // R^^2-R^2 = Q
   M w=ex(2*hs,true)*e2[E];w.e+=4*BL*e2[E];M Q=Q0+intx(a1*w)*(2*hs);
   if(fin){M wi=ex(-2*hs,true)*em2[E];wi.e+=4*BL*em2[E];M k2=M(1)+Q*wi,k2i=inv(k2),a=M(1)+a1,ai=inv(a);
    for(int K=0;K<NT;K++){M J=M(1)+c[K].j,Ji=inv(J);M CJ=I[K]+inty(c[K].j)*ht[K],CS=Ks[K]+inty(c[K].js)*ht[K];M th(tc[K]);th.dy=1;th.c[0][1]=ht[K];th.e=4*BL;
     M Ts=CS*ai-(CJ+th)*as*ai*ai;Tsm=max(Tsm,Ts.sup());
     for(int i=0;i<2;i++){M p=dens(i?c[K].f2:c[K].f1,i?c[K].g2:c[K].g1,J,Ji,ai,a,k2,k2i,Ts);emax=max(emax,p.e);M ew=ex(2*hs,true);integ(p*ew,e2[E]*hs*ht[K],i);}}}
   Q0=atx(Q,1);}}
 if(!fin)return{Q0.c[0][0],Q0.e};
 printf("min J >= %.6Lf  max|J-1| <= %.6Lf  max|Theta_s| <= %.5Lf  max density error %.2Le  Q(end)=%.2Le +- %.2Le\n",Jmin,Jdev,Tsm,emax,Q0.c[0][0],Q0.e);
 for(int i=0;i<2;i++){printf("%s in [%.10Lf, %.10Lf]\n",i?"B":"A",rA[i]-rE[i],rA[i]+rE[i]);out[2*i]=rA[i]-rE[i];out[2*i+1]=rA[i]+rE[i];}
 return{0,0};}
int main(int ac,char**av){FILE*f=fopen("data.txt","r");ns=rd(f);nt=rd(f);i0=rd(f);sub=rd(f);HP=rd(f);h=rd(f);
 for(int i=0;i<=ns;i++)sk.push_back(rd(f));for(int i=0;i<=nt;i++)tk.push_back(rd(f));
 for(V*c:{&c1,&c2})for(int i=0;i<2*ns+2;i++){vector<L> r;for(int j=0;j<2*nt+2;j++)r.push_back(rd(f));c->push_back(r);}
 for(int i=0;i<ns*sub;i++){ems.push_back(rd(f));e2.push_back(rd(f));em2.push_back(rd(f));}e2a=rd(f);e2b=rd(f);
 for(int i=0;i<nt*sub;i++){sn.push_back(rd(f));cn.push_back(rd(f));tc.push_back(rd(f));}
 IA=2*i0+8;if(ac>1)c1[2*i0+9][9]+=strtold(av[1],0); // optional sabotage
 Res r0=run(0,0,false,0,0),r1=run(1/128.L,0,false,0,0);L s=(r1.mid-r0.mid)*128,ds=(r1.rad+r0.rad)*129+1e-17L*fabsl(s);assert(fabsl(s)>ds);
 L ep=-r0.mid/s,er=(r0.rad+fabsl(ep)*ds)/(fabsl(s)-ds)*G+1e-18L*fabsl(ep);printf("area defect %.10Le +- %.1Le  slope %.6Lf  eps %.12Le +- %.1Le\n",r0.mid,r0.rad,s,ep,er);
 L o[4];run(ep,er,true,o,0);
 for(L lam:{0.647L,0.6474L,0.64741L}){L l4=lam*lam*lam*lam*(1+1e-17L);L t=l4*o[1]+o[3];printf("lambda %.5Lf: lambda^4 A+B <= %.4Le %s\n",lam,t,t<0?"PROVED":"not proved");}
 printf("critical lambda >= %.8Lf\n",powl(-o[3]/o[1],.25L));}
