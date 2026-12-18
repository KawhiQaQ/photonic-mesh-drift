// Trace-centered half-common Gram of a single, fixed Clements program.
// Accumulate by |column lag| and |pair-start lag|. No ray or Haar average.
#include <algorithm>
#include <cmath>
#include <vector>

extern "C" void program_lags(int n, const int* starts, const int* p,
                             const double* gates, double* lag) {
    // Real and imaginary planes of the relative propagator, column major.
    std::vector<double> re(n*n), im(n*n);
    for (int a=0; a<n; ++a) {
        std::fill(re.begin(), re.end(), 0.);
        std::fill(im.begin(), im.end(), 0.);
        for(int i=0; i<n; ++i) re[i*n+i]=1.;
        for (int b=a; b<n; ++b) {
            // At entry P = T_a ... T_{b-1}. For a=b it is I.
            double* bin = lag + (b-a)*n;
            const double copies = a==b ? 1. : 2.;
            for(int h=starts[b]; h<starts[b+1]; ++h) {
                const int q = p[h];
                for(int g=starts[a]; g<starts[a+1]; ++g) {
                    const int r = p[g], i=q*n+r;
                    double s=0.;
                    for(int k: {i,i+1,i+n,i+n+1}) s += re[k]*re[k]+im[k]*im[k];
                    bin[std::abs(q-r)] += copies*(.25*s-1./n);
                }
            }
            for(int h=starts[b]; h<starts[b+1]; ++h) {
                const double* v = gates+8*h;
                const int c = n*p[h];
                double *x=re.data()+c, *y=im.data()+c;
                for(int i=0; i<n; ++i) {
                    const double a0=x[i], b0=y[i], a1=x[n+i], b1=y[n+i];
                    x[i]   = v[0]*a0-v[1]*b0+v[4]*a1-v[5]*b1;
                    y[i]   = v[1]*a0+v[0]*b0+v[5]*a1+v[4]*b1;
                    x[n+i] = v[2]*a0-v[3]*b0+v[6]*a1-v[7]*b1;
                    y[n+i] = v[3]*a0+v[2]*b0+v[7]*a1+v[6]*b1;
                }
            }
        }
    }
}
