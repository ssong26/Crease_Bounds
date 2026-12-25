// Independent rigorous upper bound of S (Theorem 14 of the paper). Cartesian quadtree, rectangular interval arithmetic,
// polar form for zeta^-m, uniform y^{amin-1} scaling; shares only the parameters/weights with certify_stable.py.
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstdlib>
using namespace std;
const double PI=3.14159265358979323846;
static inline double dn(double x){return x-fabs(x)*1e-14-1e-290;}
static inline double up(double x){return x+fabs(x)*1e-14+1e-290;}
struct I{double a,b;};
static inline I operator+(I x,I y){return{dn(x.a+y.a),up(x.b+y.b)};}
static inline I operator-(I x){return{-x.b,-x.a};}
static inline I operator-(I x,I y){return x+(-y);}
static inline I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I k(double c){return{dn(c),up(c)};}
static inline I ipow(I x,double p){double u=pow(x.a,p),v=pow(x.b,p);return{dn(min(u,v)),up(max(u,v))};} // x>=0
static inline double mag(I x){return max(fabs(x.a),fabs(x.b));}
static inline double sq(double x){return x*x;}
static I icos(I t){double u=cos(t.a),v=cos(t.b),lo=min(u,v)-1e-13,hi=max(u,v)+1e-13;
  if(floor((t.b+1e-12)/(2*PI))>=ceil((t.a-1e-12)/(2*PI)))hi=1;
  if(floor((t.b+1e-12-PI)/(2*PI))>=ceil((t.a-1e-12-PI)/(2*PI)))lo=-1;return{max(lo,-1.),min(hi,1.)};}
static I isin(I t){return icos({t.a-PI/2-1e-13,t.b-PI/2+1e-13});}
double e=0.29,T1=0.68,Y=0.4;const int M=12;double T0,NM[M+1],TAIL,amin,ex;
double BS[7]={.05,.15,.3,.6,1.2,2.5,5};double BD[4]={40,55,70,85};double W[11][3]={{57,53,5},{22,86,55},{11,67,55},{10,46,63},{0,30,67},{0,0,58},{0,0,50},{0,0,36},{0,0,67},{0,0,91},{0,0,71}};
static bool dens(double u0,double u1,const double*w,I&g){ // Bernstein density range on [u0,u1]
  if(u1<=0||u0>=1)return false; double a=max(u0,0.),b=min(u1,1.);
  // quadratic: extremes at ends or vertex
  auto f=[&](double u){return 3*(w[0]*(1-u)*(1-u)+2*w[1]*u*(1-u)+w[2]*u*u)/1000/(1-T1);};
  double lo=min(f(a),f(b)),hi=max(f(a),f(b));double A=w[0]-2*w[1]+w[2],B=2*(w[1]-w[0]);
  if(A!=0){double s=-B/(2*A);if(s>a-1e-9&&s<b+1e-9){lo=min(lo,f(s));hi=max(hi,f(s));}}
  if(u0<0||u1>1)lo=0; g={max(0.,lo*(1-1e-12)),hi*(1+1e-12)};return true;}
double bound(double x0,double x1,double y0,double y1,bool&must){ must=false;
  double nx=(x0<=0&&x1>=0)?0:min(fabs(x0),fabs(x1));
  double tl=hypot(nx,y0)*(1-1e-14),th=hypot(max(fabs(x0),fabs(x1)),y1)*(1+1e-14);
  if(th<=T1)return 0; if(nx==0&&y0==0){must=true;return 0;}
  double t0=max(tl,T1);
  double r1=2-1/t0-e,r2=2*Y/(1+Y)-e,rho=(th<1.4*(1-1e-12))?r1:(tl>1.4*(1+1e-12)?r2:min(r1,r2));rho*=1-1e-12;
  double f1=1e9,f2=-1e9;for(double X:{x0,x1})for(double Z:{y0,y1}){double f=atan2(Z,X);f1=min(f1,f);f2=max(f2,f);}
  I ph={f1-1e-14,f2+1e-14},re[M+1],im[M+1];for(int m=0;m<=M;m++)re[m]=im[m]={0,0};
  bool any=false; I yy={y0,y1},ys=ipow(yy,ex),zr[M+2],zi[M+2];bool have=false;
  for(int j=0;j<7;j++){double b=BS[j];
    double xx=(x0+b<=0&&x1+b>=0)?0:min(fabs(x0+b),fabs(x1+b)),R0=hypot(xx,y0)*(1-1e-13),R1=hypot(max(fabs(x0+b),fabs(x1+b)),y1)*(1+1e-13);
    I g;if(!dens((R0-b-T1)/(1-T1)-1e-11,(R1-b-T1)/(1-T1)+1e-11,W[j],g))continue; any=true;
    if(!have){have=true;for(int m=0;m<=M+1;m++){I mod={pow(th,-m)*(1-1e-13),pow(t0,-m)*(1+1e-13)};I a={m*ph.a-1e-12,m*ph.b+1e-12};zr[m]=mod*icos(a);zi[m]=-(mod*isin(a));}}
    double Ra=max(R0,b+T1),Rb=max(R1,Ra); I c=g*I{dn(1/(2*PI*Rb)),up(1/(2*PI*Ra))}*ys;
    re[0]=re[0]+c*(k(1)+k(2*b)*zr[1]);
    I p={x0+b-1e-14,x1+b+1e-14};
    for(int m=1;m<=M;m++){ // 2(zeta+b) zeta^{-m-1} = 2 zeta^{-m}+2b zeta^{-m-1}: two enclosures, intersect
      I a=(p*zr[m+1]-yy*zi[m+1])*k(2),a2=k(2)*zr[m]+k(2*b)*zr[m+1];
      I d=(p*zi[m+1]+yy*zr[m+1])*k(2),d2=k(2)*zi[m]+k(2*b)*zi[m+1];
      re[m]=re[m]+c*I{max(a.a,a2.a),min(a.b,a2.b)};im[m]=im[m]+c*I{max(d.a,d2.a),min(d.b,d2.b)};}}
  for(int j=0;j<4;j++){double be=BD[j]*PI/180,a=PI/(2*PI-2*be),ct=cos(be)/sin(be),sb=sin(be);
    double v0=x0-y1*ct-1e-12*(1+y1),v1=x1-y0*ct+1e-12*(1+y1);I g;
    if(!dens((v0-T1)/(1-T1)-1e-11,(v1-T1)/(1-T1)+1e-11,W[7+j],g))continue;any=true;
    I v={max(v0,T1),min(v1,1.)};if(v.b<v.a)v.b=v.a; I L=ipow({y0/sb*(1-1e-14),y1/sb*(1+1e-14)},a);
    I Wm[M+1];double co=1;for(int m=0;m<=M;m++){if(m)co*=(m-1-a)/m;Wm[m]=ipow(v,a-m)*k(co);}
    I D=Wm[0]*Wm[0]+L*L,iD={dn(1/D.b),up(1/D.a)};
    I dr=Wm[0]*iD,di=-(L*iD); // refine Re/Im of 1/(W+iL): W/(W^2+L^2) decreasing in L, unimodal in W
    {auto F=[](double w,double l){return w/(w*w+l*l);};double lo=min(F(Wm[0].a,L.b),F(Wm[0].b,L.b)),hi=max(F(Wm[0].a,L.a),F(Wm[0].b,L.a));if(Wm[0].a<=L.a&&L.a<=Wm[0].b)hi=max(hi,.5/L.a);dr={dn(lo),up(hi)};
     lo=min(F(L.a,Wm[0].b),F(L.b,Wm[0].b));hi=max(F(L.a,Wm[0].a),F(L.b,Wm[0].a));if(L.a<=Wm[0].a&&Wm[0].a<=L.b)hi=max(hi,.5/Wm[0].a);di={-up(hi),-dn(lo)};}
    I c=ipow(yy,max(0.,a-1+ex))*k(pow(sb,1-a)*a/(PI*sb))*g; if(a-1+ex<1e-12)c=k(pow(sb,1-a)*a/(PI*sb))*g;
    I Cr[M+1],Ci[M+1];Cr[0]=dr;Ci[0]=di;
    for(int m=1;m<=M;m++){I r={0,0},s={0,0};for(int q=1;q<=m;q++){r=r+Wm[q]*Cr[m-q];s=s+Wm[q]*Ci[m-q];}Cr[m]=-(r*dr-s*di);Ci[m]=-(r*di+s*dr);}
    for(int m=0;m<=M;m++){re[m]=re[m]+c*Cr[m];im[m]=im[m]+c*Ci[m];}}
  if(!any)return 0;
  double S=sq(mag(re[0]))*(NM[0]+TAIL);for(int m=1;m<=M;m++)S+=.5*NM[m]*(sq(mag(re[m]))+sq(mag(im[m])));
  double q=2*amin-1; // int y^{-2ex} dy, -2ex+1=2amin-1
  return 2*S/rho*(x1-x0)*(pow(y1,q)-pow(y0,q)+1e-15*pow(y1,q))/q*(1+1e-10);}
struct R{double s=0;long n=0;int md=0;};
void rec(double x0,double x1,double y0,double y1,double tol,int d,R&r){bool m;double v=bound(x0,x1,y0,y1,m);
  if(m||(v>tol&&d<60)||!(v==v)){double xm=(x0+x1)/2,ym=(y0+y1)/2;rec(x0,xm,y0,ym,tol,d+1,r);rec(xm,x1,y0,ym,tol,d+1,r);rec(x0,xm,ym,y1,tol,d+1,r);rec(xm,x1,ym,y1,tol,d+1,r);return;}
  r.s+=v;r.n++;r.md=max(r.md,d);}
int main(int c,char**v){double tol=atof(v[1]);if(c>2)e=atof(v[2]);
  T0=2/(2-e)-T1;amin=PI/(2*PI-2*BD[0]*PI/180);ex=1-amin;
  for(int m=0;m<=M;m++)NM[m]=2*PI*(pow(T0,2*m+1)/(2*m+1)-(2-e)*pow(T0,2*m+2)/(2*m+2))*(1+1e-12);
  double q=sq(T0/T1);TAIL=4*PI*T0*pow(q,M+1)/(2*M+3)/(1-q)*(1+1e-12);
  const int n=64;const double L=64;vector<R> rs(n*n/2);
  #pragma omp parallel for schedule(dynamic)
  for(int k=0;k<n*n/2;k++){int i=k%n,j=k/n;double h=2*L/n;rec(-L+i*h,-L+(i+1)*h,j*h,(j+1)*h,tol,0,rs[k]);}
  double s=0;long N=0;int md=0;for(auto&r:rs){s+=r.s;N+=r.n;md=max(md,r.md);}
  // outside box: |zeta|>64, l>=63, only wedges; crude (sum K_j)^2<=4 sum K_j^2 (no disjointness used)
  double f=0;for(int j=0;j<4;j++){double be=BD[j]*PI/180,a=PI/(2*PI-2*be),l=63,wm=pow(1+T0,a),g=3*W[7+j][2]/1000/(1-T1);
    double K=g*a*wm/(PI*sin(be)*sq(1-wm/pow(l,a)));f+=4*NM[0]*K*K*2*(1-T1)*sin(be)*pow(l,-2*a-1)/(2*a+1)/(2*Y/(1+Y)-e);}
  printf("tol %g e %g T0 %.6f: box %.5f far %.5f  S<= %.5f  cells %ld depth %d\n",tol,e,T0,s,f,s*(1+1e-8)+f,N,md);}
