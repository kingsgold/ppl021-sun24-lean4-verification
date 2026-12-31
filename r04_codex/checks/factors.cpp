// Traverse by y and its ordered factors, followed by the sorted tail z <= w.
#include <cstdio>
int main() {
    constexpr int N=65536;
    unsigned char flags[N+1]={};
    bool visited[257]={};
    unsigned nodes[5]={1,0,0,0,0};
    for (int y=1; y*y<=N; ++y) {
        for (int u=1; u<=y; ++u) {
            if (y%u) continue;
            int v=y/u, x=(v-6*u)*(v-6*u);
            if (x>256) continue;
            int f=x*x+y*y;
            if (f>N) continue;
            if (!visited[u]) {++nodes[1]; visited[u]=true;}
            ++nodes[2];
            for (int z=0; f+2*z*z<=N; ++z) {
                ++nodes[3];
                for (int w=z; f+z*z+w*w<=N; ++w) {
                    ++nodes[4];
                    int s=z*z+w*w;
                    flags[f+s] |= (s%3 ? 3 : 1);
                }
            }
        }
    }
    for (unsigned a:nodes) std::fprintf(stderr,"%u ",a);
    std::fprintf(stderr,"4\n");
    return std::fwrite(flags,1,N+1,stdout)==N+1 ? 0:1;
}
