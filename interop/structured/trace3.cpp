// Copyright 2026 Cavallina formalization contributors. Apache-2.0.
// Determinant in F_p[z]/(z^4) by sparse symmetric elimination, no floating point.
// Each nonzero cubic/constant witness proves a nonzero rational trace.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Long=int64_t;
static Long p;
static bool prime(int a){for(int i=2;i*i<=a;i++)if(a%i==0)return false;return a>1;}
static Long inv(Long a){
 if(!a)throw domain_error("zero pivot");
 Long r=1;
 for(int b=int(p-2);b;b>>=1){if(b&1)r=r*a%p;a=a*a%p;}
 if(r*a==0)throw domain_error("zero pivot");
 return r;
}
struct Jet{
 Long a=0,b=0,c=0,d=0;
 Jet operator*(const Jet& y)const{
   return {a*y.a%p,(a*y.b+b*y.a)%p,(a*y.c+b*y.b+c*y.a)%p,
           (a*y.d+b*y.c+c*y.b+d*y.a)%p};
 }
 void subprod(const Jet& x,const Jet& y){
   a=(a-x.a*y.a)%p;
   b=(b-x.a*y.b-x.b*y.a)%p;
   c=(c-x.a*y.c-x.b*y.b-x.c*y.a)%p;
   d=(d-x.a*y.d-x.b*y.c-x.c*y.b-x.d*y.a)%p;
 }
 Jet reciprocal()const{
   Long x=inv(a), y=(-b*x%p)*x%p, z=(-(b*y+c*x)%p)*x%p, t=(-(b*z+c*y+d*x)%p)*x%p;
   return {x,y,z,t};
 }
};
using Pt=pair<int,int>;
static void order(vector<Pt> v,vector<Pt>& out) {
 if(v.size()<=10){out.insert(out.end(),v.begin(),v.end());return;}
 auto idx=[](Pt x,int k){return k==0?x.first:k==1?x.second:x.first+x.second;};
 int k=0,best=-1;
 for(int a=0;a<3;a++){
   int low=1000000,high=0;for(auto x:v){low=min(low,idx(x,a));high=max(high,idx(x,a));}
   if(high-low>best){best=high-low;k=a;}
 }
 vector<int>w;for(auto x:v)w.push_back(idx(x,k));
 sort(w.begin(),w.end());int mid=w[w.size()/2];
 vector<Pt>a,b,s;
 for(auto x:v)(idx(x,k)<mid?a:idx(x,k)>mid?b:s).push_back(x);
 order(a,out);order(b,out);out.insert(out.end(),s.begin(),s.end());
}
static Jet compute(int n){
 vector<Pt> v,u;
 for(int i=1;i<n;i++)for(int j=1;j<n-i;j++)v.emplace_back(i,j);
 order(v,u);
 int N=int(u.size());
 vector<int> ix(n*n,-1);
 for(int i=0;i<N;i++)ix[u[i].first*n+u[i].second]=i;
 vector<unordered_map<int,Jet>> G(N);
 for(int i=0;i<N;i++){
   G[i][i]={6,0,0,0};
   for(int k=0;k<3;k++){
     int a=u[i].first+(k!=1),b=u[i].second+(k==0?0:k==1?1:-1);
     if(a+b>=n||b<1)continue;
     int j=ix[a*n+b];
     if(j<0)throw runtime_error("bad indexing");
     G[min(i,j)][max(i,j)]={1,k==2?2:-1,0,0};
   }
 }
 Jet det={1,0,0,0};
 for(int i=0;i<N;i++){
   Jet pivot=G[i].at(i),r=pivot.reciprocal();det=det*pivot;
   G[i].erase(i);
   vector<pair<int,Jet>> row(G[i].begin(),G[i].end());
   sort(row.begin(),row.end(),[](const auto& a,const auto& b){return a.first<b.first;});
   for(size_t j=0;j<row.size();j++){
     auto& next=G[row[j].first];Jet f=row[j].second*r;
     for(size_t k=j;k<row.size();k++)next[row[k].first].subprod(f,row[k].second);
   }
   G[i].clear();
 }
 return det;
}
int main(int argc,char** argv){
 int first=argc>1?stoi(argv[1]):4, last=argc>2?stoi(argv[2]):32;
 cout<<"n,N,p,c0,c1,c2,c3,trace_cube_mod_p\n";
 for(int n=first;n<=last;n++){
   if(n<4||n>512)return 1;
   bool passed=false;
   for(p=1000003;p<1000500;p+=2){
     if(!prime(int(p)))continue;
     try{
       Jet d=compute(n);
       if(d.b!=0)throw runtime_error("nonzero trace");
       if(!d.d)continue;
       cout<<n<<","<<(n-1)*(n-2)/2<<","<<p<<","<<(p+d.a)%p<<",0,"<<(p+d.c)%p<<","
           <<(p+d.d)%p<<","<<(p+3*d.d*inv(d.a)%p)%p<<endl;
       passed=true;break;
     }catch(const domain_error&){continue;}
   }
   if(!passed)return 2;
 }
}
