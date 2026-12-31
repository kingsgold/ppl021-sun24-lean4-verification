// Reconstruct from both signs of p and the other root q.
// 12u=q-(v-6u), 2v=q+(v-6u), 24y=q^2-p^2.
#include <iostream>
#include <array>
int main() {
    constexpr int top=65536;
    std::array<char,top+1> bits{};
    std::array<bool,257> seen{};
    unsigned first=0, pairs=0, triples=0, leaves=0;
    for (int q=80;q>0;--q) {
        for (int p=-16;p<=16;++p) {
            if (q+p<=0 || q-p<=0 || (q-p)%12 || (q+p)%2) continue;
            int u=(q-p)/12;
            int y=(q*q-p*p)/24;
            int base=p*p*p*p+y*y;
            if (base>top) continue;
            if (!seen.at(u)) ++first;
            seen.at(u)=true;
            ++pairs;
            // Enumerate the larger coordinate first. A new z-prefix appears on the diagonal.
            for (int w=256;w>=0;--w) {
                if (w*w>top-base) continue;
                for (int z=w;z>=0;--z) {
                    int n=base+w*w+z*z;
                    if (n>top) continue;
                    triples += z==w;
                    ++leaves;
                    bits.at(n) |= 1;
                    if (w%3 || z%3) bits.at(n) |= 2;
                }
            }
        }
    }
    std::cerr<<1<<' '<<first<<' '<<pairs<<' '<<triples<<' '<<leaves<<" 4\n";
    std::cout.write(bits.data(),bits.size());
    return !std::cout;
}
