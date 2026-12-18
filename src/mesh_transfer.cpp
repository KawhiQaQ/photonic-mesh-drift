// Right multiply a complex matrix by a sequence of adjacent two-port gates.
// The two real planes are column-major to stream adjacent elements of each port.
#include <algorithm>
#include <vector>

extern "C" void mesh_transfer(int n, int count, const int* ports, const double* coefficients,
                              double* real, double* imag) {
    std::vector<int> first(n), last(n);
    for (int p = 0; p < n; ++p) {
        first[p] = last[p] = p;
        real[p * n + p] = 1.;
    }
    for (int j = 0; j < count; ++j) {
        const int p = ports[j], q = p + 1;
        const int lo = std::min(first[p], first[q]), hi = std::max(last[p], last[q]);
        first[p] = first[q] = lo;
        last[p] = last[q] = hi;
        const double* t = coefficients + 8 * j;
        double* ar = real + p*n;
        double* ai = imag + p*n;
        double* br = real + q*n;
        double* bi = imag + q*n;
        for (int i = lo; i <= hi; ++i) {
            const double x = ar[i], y = ai[i], z = br[i], w = bi[i];
            ar[i] = (t[0]*x - t[1]*y) + (t[4]*z - t[5]*w);
            ai[i] = (t[1]*x + t[0]*y) + (t[5]*z + t[4]*w);
            br[i] = (t[2]*x - t[3]*y) + (t[6]*z - t[7]*w);
            bi[i] = (t[3]*x + t[2]*y) + (t[7]*z + t[6]*w);
        }
    }
}
