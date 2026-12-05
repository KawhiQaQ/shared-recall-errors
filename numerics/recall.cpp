#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using std::vector;
using I = std::int64_t;
struct Result { vector<int> state; int sweeps, flips; };
Result relax(const vector<int>& X, const vector<int>& field, vector<int> state,
             int n,int p,int d,int a,int b,std::uint64_t seed, bool cyclic=false) {
    vector<int> m(p), order(n);
    std::iota(order.begin(),order.end(),0);
    for(int i=0;i<n;i++) for(int j=0;j<p;j++) m[j]+=state[i]*X[i*p+j];
    std::mt19937_64 rng(seed);
    int flips=0;
    for(int sweep=1;;sweep++) {
        if(!cyclic) std::shuffle(order.begin(),order.end(),rng);
        int changed=0;
        for(int i:order) {
            int xy=std::inner_product(m.begin(),m.end(),X.begin()+i*p,0);
            I h=I(b)*d*(xy-p*state[i])+I(a)*n*field[i];
            if(h*state[i]>=0) continue;
            state[i]=-state[i]; ++changed;
            for(int j=0;j<p;j++) m[j]+=2*state[i]*X[i*p+j];
        }
        flips+=changed;
        if(!changed) return {std::move(state),sweep,flips};
    }
}
int main(int argc,char** argv) {
    if(argc!=10 && argc!=11) return 2;
    std::string mode=argc==11 ? argv[10] : "regular";
    if(mode!="regular" && mode!="audit" && mode!="random" && mode!="random-cyclic" && mode!="half" && mode!="quarter") return 2;
    int n=std::stoi(argv[1]),d=std::stoi(argv[2]),p=std::stoi(argv[3]),
        k=std::stoi(argv[4]),a=std::stoi(argv[5]),b=std::stoi(argv[6]),
        banks=std::stoi(argv[7]),seed=std::stoi(argv[8]),origin=std::stoi(argv[9]);
    const int stride=mode=="half"?2:(mode=="quarter"?4:1);
    if(d+stride*k>n||stride*k>d||n%stride!=0||p<2||banks<1||banks>n||origin<0||origin>2) return 3;
    std::mt19937_64 rng(seed);
    vector<int> X(n*p),A(n*p),c(p),f(n),f2(n),s(n),ref(n);
    for(int& v:X) v=(rng()&1)?1:-1;
    for(int& v:A) v=(rng()&1)?1:-1;
    for(int i=0;i<n;i++){
        int t=A[i*p];
        for(int j=0;j<p;j++) A[i*p+j]*=t;
    }
    // The cyclic windows at offsets u and u+k have intersection d-k.
    auto make_field=[&](int shift,vector<int>& out){
        std::fill(c.begin(),c.end(),0);
        for(int h=0;h<d;h++) for(int j=0;j<p;j++) c[j]+=A[((h+shift)%n)*p+j];
        int old=shift;
        for(int i=0;i<n;i++){
            int bank=I(i)*banks/n, start=I(bank)*n/banks+shift;
            while(old<start){
                for(int j=0;j<p;j++) c[j]+=A[((old+d)%n)*p+j]-A[(old%n)*p+j];
                ++old;
            }
            out[i]=std::inner_product(c.begin(),c.end(),X.begin()+i*p,0);
        }
    };
    if(mode=="random" || mode=="random-cyclic") {
        // Sample a fresh uniform source menu for each bank, independently of the patterns.
        std::mt19937_64 wire_rng(seed+987654321);
        vector<int> menu(n), swaps(d+k), second(p);
        std::iota(menu.begin(),menu.end(),0);
        for(int bank=0;bank<banks;bank++){
            std::fill(c.begin(),c.end(),0); std::fill(second.begin(),second.end(),0);
            for(int q=0;q<d+k;q++){
                swaps[q]=std::uniform_int_distribution<int>(q,n-1)(wire_rng);
                std::swap(menu[q],menu[swaps[q]]);
                for(int j=0;j<p;j++){
                    int v=A[menu[q]*p+j];
                    if(q<d) c[j]+=v;
                    if(q>=k) second[j]+=v;
                }
            }
            int end=I(bank+1)*n/banks;
            for(int i=I(bank)*n/banks;i<end;i++){
                f[i]=std::inner_product(c.begin(),c.end(),X.begin()+i*p,0);
                f2[i]=std::inner_product(second.begin(),second.end(),X.begin()+i*p,0);
            }
            for(int q=d+k-1;q>=0;q--) std::swap(menu[q],menu[swaps[q]]);
        }
    } else {
        make_field(0,f);make_field(stride*k,f2);
        if(stride>1) for(int i=0;i<n;i++) if(i%stride!=0) f2[i]=f[i];
    }
    for(int i=0;i<n;i++) {
        s[i]=origin==0?X[i*p]:origin==1?X[i*p+1]:((rng()&1)?1:-1);
        ref[i]=X[i*p+(origin==1 && a<b ? 1:0)];
    }
    auto r=relax(X,f,s,n,p,d,a,b,seed+13579,mode=="random-cyclic");
    auto t=relax(X,f2,s,n,p,d,a,b,seed+24680,mode=="random-cyclic");
    int e=0,e2=0,both=0,raw=0,raw2=0,rawboth=0,delta=0,delta2=0,et=0,ec=0;
    for(int i=0;i<n;i++){
        bool u=r.state[i]!=ref[i],v=t.state[i]!=ref[i];
        bool h=I(b)*d+I(a)*ref[i]*f[i]<0, z=I(b)*d+I(a)*ref[i]*f2[i]<0;
        e+=u;e2+=v;both+=u&&v;raw+=h;raw2+=z;rawboth+=h&&z;delta+=u!=h;delta2+=v!=z;
        et+=r.state[i]!=X[i*p];ec+=r.state[i]!=X[i*p+1];
    }
    if(mode=="audit") {
        for(const auto* v:{&X,&A,&f,&f2,&s,&r.state,&t.state}){
            for(int z:*v) std::cout<<z<<' ';
            std::cout<<'\n';
        }
    }
    std::cout<<n<<','<<d<<','<<p<<','<<k<<','<<a<<','<<b<<','<<banks<<','<<seed<<','<<origin
       <<','<<e<<','<<e2<<','<<both<<','<<raw<<','<<raw2<<','<<rawboth<<','<<delta
       <<','<<delta2<<','<<et<<','<<ec<<','<<r.sweeps<<','<<t.sweeps<<','<<r.flips<<','<<t.flips<<'\n';
}
