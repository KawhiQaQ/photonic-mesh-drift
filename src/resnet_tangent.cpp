// Directional derivative of one ordered matrix product, at the nominal program.
#include <complex>
#include <vector>
using Z = std::complex<double>;

extern "C" void tangent(int n, int count, const int* port, const Z* base,
                        const Z* diff, const double* tail, Z* dy) {
    // Columns are contiguous. dy starts at zero.
    std::vector<Z> x(n*n);
    for (int k=0; k<n; ++k) x[k*n+k] = 1.;
    for (int g=0; g<count; ++g) {
        const int h = n*port[g];
        const Z *a=base+4*g, *b=diff+4*g;
        for (int j=h; j<h+n; ++j) {
            const Z u=x[j], v=x[j+n], p=dy[j], q=dy[j+n];
            dy[j]   = p*a[0]+q*a[2]+u*b[0]+v*b[2];
            dy[j+n] = p*a[1]+q*a[3]+u*b[1]+v*b[3];
            x[j]   = u*a[0]+v*a[2];
            x[j+n] = u*a[1]+v*a[3];
        }
    }
    for (int k=0; k<n; ++k)
        for (int j=0; j<n; ++j)
            dy[k*n+j] += Z(0.,tail[k])*x[k*n+j];
}
