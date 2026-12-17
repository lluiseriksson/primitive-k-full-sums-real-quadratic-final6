// Exhaustive ideal and unit join. All comparisons in the quadratic field are exact.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using I = __int128_t;
using U = uint64_t;
using L = int64_t;
struct Z { L a,b; };
int D,t,c,k,s,Q;
L B;
I bound;
Z eps,inv;
L narrow(I a) { assert(a>=INT64_MIN && a<=INT64_MAX); return L(a); }
Z operator-(Z x){return {-x.a,-x.b};}
Z operator+(Z x,Z y){return {x.a+y.a,x.b+y.b};}
Z operator*(Z x,Z y){
    I a=x.a,b=x.b;
    return {narrow(a*y.a+c*b*y.b),narrow(a*y.b+b*y.a+t*b*y.b)};
}
Z bar(Z x){return {x.a+t*x.b,-x.b};}
I mag(I x){return x<0?-x:x;}
I norm(Z x){return mag(I(x.a)*(x.a+t*x.b)-I(c)*x.b*x.b);}
bool pos(Z x){
    I a=2*I(x.a)+t*x.b,b=x.b;
    if(!b)return a>0;
    if(!a || (a>0)==(b>0))return b>0;
    return (a*a>D*b*b)==(a>0);
}
Z abs1(Z x){return pos(x)?x:-x;}
bool secondOK(Z x){return !pos(abs1(bar(x))+Z{-B,0});}
Z reduceUnit(Z x){
    x=abs1(x);
    while(pos(abs1(bar(x))+-x) && pos(abs1(bar(x))*inv+-x))x=x*eps;
    while(!pos(abs1(bar(x))+-x) && !pos(abs1(bar(x))+-(x*inv)))x=x*inv;
    return x;
}
I gcd128(I a,I b){while(b){I u=a%b;a=b;b=u;}return a;}
bool coprime(Z x,Z y){
    I g=gcd128(norm(x),norm(y));
    return gcd128(gcd128(g,mag(I(x.a)*y.b-I(x.b)*y.a)),
                  mag(I(x.a)*(y.a+t*y.b)-I(c)*x.b*y.b))==1;
}
struct Prime{int q;Z pi;};
vector<Prime> primes;
vector<Z> anchors;
U digest=0;
void generate(size_t start,I n,Z a){
    Z x=a;
    while(!pos(x+Z{-B,0}) && (x.a!=B || x.b))x=x*eps;
    anchors.push_back(x);
    digest+=U(n);
    for(size_t i=start;i<primes.size();i++){
        auto [q,p]=primes[i];
        I m=n;
        Z b=a;
        for(int j=1;;j++){
            if(m>bound/q){if(j<=k)return;break;}
            m*=q;
            b=reduceUnit(b*p);
            assert(norm(b)==m);
            if(j>=k)generate(i+1,m,b);
        }
    }
}
void ideals(){
    vector<bool> prime(Q+1,true),good(Q+1);
    for(int p=2;p<=Q;p++)if(prime[p]){
        good[p]=true;
        if(p<=Q/p)good[p*p]=true;
        for(int j=p+p;j<=Q;j+=p)prime[j]=false;
    }
    int r=1;
    while(r*r<2209*Q)r++;
    for(int b=-r/3;b<=r/3;b++)for(int a=-r;a<=r;a++){
        Z x{a,b};
        I n=norm(x);
        if(n<2||n>Q||!good[n]||!pos(x))continue;
        if(!prime[n] && b)continue; // rational p in the inert case only, checked below
        Z y=reduceUnit(x);
        if(y.a==a&&y.b==b)primes.push_back({int(n),x});
    }
    vector<bool> degree1(Q+1,false);
    for(auto p:primes)if(prime[p.q])degree1[p.q]=true;
    erase_if(primes,[&](Prime p){return !prime[p.q]&&degree1[p.pi.a];});
    sort(primes.begin(),primes.end(),[](Prime a,Prime b){
        return tie(a.q,a.pi.a,a.pi.b)<tie(b.q,b.pi.a,b.pi.b);});
    generate(0,1,{1,0});
}
// Unsigned overflow is intentional. Hashes are additive, and only reject misses.
U key(Z x){return U(x.a)*0x9e3779b97f4a7c15ULL+U(x.b)*0xd6e8feb86659fd93ULL;}
struct Item{U h;Z x;};
bool byhash(Item a,Item b){return a.h<b.h;}
struct Buckets{
    vector<Item> items;
    vector<size_t> ends;
    explicit Buckets(size_t m):ends(m+1){}
    void add(Z x, size_t i){items.push_back({U(i),x});ends[i+1]++;}
    void arrange(){
        for(size_t i=1;i<ends.size();i++)ends[i]+=ends[i-1];
        vector<size_t> ptr=ends;
        for(size_t i=0;i+1<ends.size();i++){
            while(ptr[i]<ends[i+1]){
                auto &u=items[ptr[i]];
                size_t j=u.h;
                u.h=key(u.x);
                auto at=ptr[j]++;
                if(j!=i)swap(u,items[at]);
            }
            if(ends[i+1]-ends[i]>256)
                sort(items.begin()+ends[i],items.begin()+ends[i+1],byhash);
        }
    }
};
U pairs=0,hits=0,raw=0;
vector<Item> target;
vector<uint32_t> offsets;
constexpr unsigned PAGE=20;
void check(Z x,Z y,U h){
    unsigned j=h>>(64-PAGE);
    for(size_t i=offsets[j];i<offsets[j+1];i++){
        if(target[i].h!=h)continue;
        Z z=target[i].x;
        if(x.a+y.a!=z.a||x.b+y.b!=z.b)continue;
        hits++;
        if(!coprime(x,y))continue;
        raw++;
        cout<<"hit "<<x.a<<" "<<x.b<<" "<<y.a<<" "<<y.b<<" "<<-z.a<<" "<<-z.b<<"\n";
    }
}
void match(Buckets& a,Buckets& b){
    if(target.empty())return;
    a.arrange();b.arrange();
    offsets.assign((1<<PAGE)+1,0);
    sort(target.begin(),target.end(),byhash);
    for(auto &z:target)offsets[1+(z.h>>(64-PAGE))]++;
    for(size_t i=1;i<offsets.size();i++)offsets[i]+=offsets[i-1];
    // Visit short intervals of the cyclic key in order of the sum of
    // the two page indices. The carry can only move to the next page.
    constexpr int P=29,H=9,A=1<<H;
    auto secondary=[](U h){return unsigned((h>>(64-H))<<(P-H))|(unsigned(h>>9)&((1u<<(P-H))-1));};
    if(a.items.size()<2000){
        for(size_t l=0;l+1<a.ends.size();l++){
            pairs+=(a.ends[l+1]-a.ends[l])*(b.ends[l+1]-b.ends[l]);
            for(size_t i=a.ends[l];i<a.ends[l+1];i++)
                for(size_t j=b.ends[l];j<b.ends[l+1];j++)
                    check(a.items[i].x,b.items[j].x,a.items[i].h+b.items[j].h);
        }
        return;
    }
    vector<U> f(1u<<(P-6)),g(1u<<(P-6));
    for(auto &z:target){
        unsigned j=z.h>>(64-P),v=secondary(z.h);
        f[j>>6]|=1ULL<<(j&63);g[v>>6]|=1ULL<<(v&63);
    }
    vector<U> keys;
    for(auto &v:b.items)keys.push_back(v.h);
    auto scan=[&](size_t ap,size_t ae,size_t bp,size_t be){
        if(ap==ae||bp==be)return;
        for(size_t m=ap;m<ae;m++){
            U x=a.items[m].h;
            for(size_t n=bp;n<be;n++){
                U h=x+keys[n];
                unsigned p=h>>(64-P);
                if(((f[p>>6]>>(p&63))&1)==0)continue;
                unsigned q=secondary(h);
                if((g[q>>6]>>(q&63))&1)check(a.items[m].x,b.items[n].x,h);
            }
        }
    };
    vector<size_t> first,second;
    bool blocked=a.ends.size()<=1025 && a.items.size()>2000;
    auto pages=[](vector<size_t>& index,Buckets& u,size_t l){
        size_t i=u.ends[l],end=u.ends[l+1];
        if(end-i<=256)sort(u.items.begin()+i,u.items.begin()+end,byhash);
        for(unsigned j=0;j<A;j++){
            index.push_back(i);
            while(i<end && u.items[i].h>>(64-H)==j)i++;
        }
        index.push_back(end);
    };
    for(size_t l=0;l+1<a.ends.size();l++){
        size_t ap=a.ends[l],ae=a.ends[l+1],bp=b.ends[l],be=b.ends[l+1];
        pairs+=(ae-ap)*(be-bp);
        if(!blocked){scan(ap,ae,bp,be);continue;}
        pages(first,a,l);pages(second,b,l);
        for(size_t i=bp;i<be;i++)keys[i]=b.items[i].h;
    }
    if(!blocked)return;
    for(unsigned z=0;z<A;z++)for(size_t start=0;start<first.size();start+=A+1){
        if(first[start]==first[start+A])continue;
        for(unsigned j=0;j<A;j++){
            size_t x=start+j,y=start+((z-j)&(A-1));
            scan(first[x],first[x+1],second[y],second[y+1]);
        }
    }
}
L residue(I x,L n){L u=x%n;return u<0?u+n:u;}
bool dividesPrime(Prime p,Z x){
    Z h=Z{x.a%p.q,x.b%p.q}*bar(p.pi);
    return h.a%p.q==0 && h.b%p.q==0;
}
void branch(Prime p,const vector<Z>& left,const vector<Z>& right,const vector<Z>& sums){
    if(left.empty()||right.empty()||sums.empty())return;
    Z w{1,0};
    for(int j=0;j<k;j++)w=reduceUnit(w*p.pi);
    // Two necessary congruences from multiplication by the conjugate of w.
    L n=narrow(norm(w)),d=narrow(gcd128(mag(w.a),mag(w.b))),m=n/d;
    Z v=bar(w);
    auto slot=[&](Z x){
        if(n==1)return L(0);
        // Divisibility by w requires both coefficients 0 modulo n.
        // Also w is a multiple of d, so the second coefficient vanishes mod d.
        I r=I(v.a)*x.a+I(c)*v.b*x.b;
        I u=I(v.b)*x.a+I(v.a+t*v.b)*x.b;
        return residue((gcd128(mag(v.b)/d,m)==1?u:r)/d,m)*d+residue(x.b,d);
    };
    Buckets xs(n),ys(n);
    target.clear();
    for(Z x:sums){
        auto record=[](Z z){target.push_back({key(z),z});target.push_back({key(-z),-z});};
        if(!pos(x+Z{-2*B,0}))record(x*eps);
        for(Z y=x;secondOK(y);y=y*inv)record(y);
    }
    for(Z x:left)xs.add(x,slot(x));
    for(Z x:right){
        for(Z y=x;secondOK(y);y=y*inv){
            ys.add(-y,slot(y));
            if(p.q>1)ys.add(y,slot(-y));
        }
    }
    U before=pairs;
    match(xs,ys);
    cerr<<"q="<<p.q<<" target="<<target.size()<<" pairs="<<pairs-before<<'\n';
}
void walk(Prime p,const vector<Z>& a,const vector<Z>& b,const vector<Z>& z){
    branch(p,a,b,z);
    if(&a!=&b)branch(p,b,a,z);
}
// Group by the exact support at primes of norm two and three.
// If there is a binary prime, each admissible support triple has a nonempty target.
void search(){
    if(primes.empty()||primes.front().q!=2){
        for(auto p:primes){
            if(p.q>19)break;
            vector<Z> sums;
            size_t keep=0;
            for(Z x:anchors){
                if(dividesPrime(p,x))sums.push_back(x);
                else anchors[keep++]=x;
            }
            anchors.resize(keep);
            branch(p,anchors,anchors,sums);
        }
        branch({1,{1,0}},anchors,anchors,anchors);
        return;
    }
    unsigned count=0,required=0;
    for(auto p:primes){
        if(p.q>3)break;
        if(p.q==2)required|=1U<<count;
        ++count;
    }
    assert(count<=4);
    unsigned size=1U<<count;
    vector<vector<Z>> groups(size);
    for(Z x:anchors){
        unsigned mask=0;
        for(unsigned i=0;i<count;i++)if(dividesPrime(primes[i],x))mask|=1U<<i;
        groups[mask].push_back(x);
    }
    // Compute a divisor with largest norm at most nine among submasks.
    vector<Prime> best(size,{1,{1,0}});
    for(unsigned m=1;m<size;m++){
        for(unsigned b=m;b;b=(b-1)&m){
            Prime p{1,{1,0}};
            for(unsigned i=0;i<count;i++)if(b&(1U<<i)){
                p.q*=primes[i].q;
                p.pi=reduceUnit(p.pi*primes[i].pi);
            }
            if(p.q<=9 && p.q>best[m].q)best[m]=p;
        }
    }
    for(unsigned i=0;i<size;i++)for(unsigned j=i;j<size;j++)for(unsigned l=j;l<size;l++){
        if((i&j)||(i&l)||(j&l)||((i|j|l)&required)!=required)continue;
        unsigned a=i,b=j,z=l;
        if(best[a].q>best[z].q)swap(a,z);
        if(best[b].q>best[z].q)swap(b,z);
        assert(best[z].q>=2);
        walk(best[z],groups[a],groups[b],groups[z]);
    }
}
int main(int argc,char**argv){
    assert(argc==4||argc==5);
    D=atoi(argv[1]);k=atoi(argv[2]);s=atoi(argv[3]);
    assert(k==5&&s>=1&&s<=42);
    t=D%2;c=(D-t)/4;
    switch(D){case 37:eps={5,2};break;case 41:eps={27,10};break;
       case 44:eps={10,3};break;case 57:eps={131,40};break;
       case 73:eps={943,250};break;case 76:eps={170,39};break;
       default:abort();}
    inv=bar(eps);assert(norm(eps)==1);if((eps*inv).a<0)inv=-inv;
    B=1LL<<s;bound=I(B)*B;
    Q=1;while(I(Q+1)*(Q+1)*(Q+1)*(Q+1)*(Q+1)<=bound)Q++;
    ideals();
    size_t total=anchors.size();
    if(argc==5){
        static_assert(sizeof(Z)==16);
        ofstream data(argv[4],ios::binary);
        data.write(reinterpret_cast<const char*>(anchors.data()),total*sizeof(Z));
        data.close();
        assert(data.good());
    }
    cerr<<"ideals="<<total<<"\n";
    search();
    cout<<"join "<<D<<" "<<k<<" "<<s<<" "<<primes.size()<<" "<<total<<" "<<digest<<" "<<pairs<<" "<<hits<<" "<<raw<<'\n';
}
