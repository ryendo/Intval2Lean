#include <kv/interval.hpp>
#include <kv/rdouble.hpp>
#include <boost/version.hpp>
#include <chrono>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>

using Box = kv::interval<double>;
using Matrix = std::vector<Box>;

Matrix load(const std::string& path, int n) {
    std::ifstream in(path, std::ios::binary);
    in.exceptions(std::ios::failbit | std::ios::badbit);
    Matrix a(n*n);
    for (auto& x : a) {
        double ends[2];
        in.read(reinterpret_cast<char*>(ends), sizeof ends);
        x = Box(ends[0], ends[1]);
    }
    return a;
}

Matrix product(const Matrix& a, const Matrix& b, int n) {
    Matrix c(n*n);
    for (int j=0; j<n; ++j)
        for (int i=0; i<n; ++i) {
            Box s(0.);
            for (int k=0; k<n; ++k)
                s += a[i+k*n] * b[k+j*n];
            c[i+j*n] = s;
        }
    return c;
}

int main(int argc, char** argv) {
    static_assert(sizeof(double)==8 && std::numeric_limits<double>::is_iec559);
    if (argc!=4 || __BYTE_ORDER__!=__ORDER_LITTLE_ENDIAN__) return 2;
    const std::string dir = std::string(argv[1]) + "/";
    const int n = std::stoi(argv[2]), reps = std::stoi(argv[3]);
    auto a = load(dir+"A",n), b = load(dir+"B",n);
    auto c = product(a,b,n);
    std::ofstream times(dir+"kv.times");
    times.exceptions(std::ios::failbit | std::ios::badbit);
    times.precision(17);
    for (int i=0; i<reps; ++i) {
        auto start = std::chrono::steady_clock::now();
        auto next = product(a,b,n);
        auto stop = std::chrono::steady_clock::now();
        times << std::chrono::duration<double>(stop-start).count() << '\n';
        c.swap(next);
    }
    std::ofstream out(dir+"kv",std::ios::binary);
    out.exceptions(std::ios::failbit | std::ios::badbit);
    for (auto& x : c) {
        double ends[] = {x.lower(),x.upper()};
        out.write(reinterpret_cast<char*>(ends), sizeof ends);
    }
    std::cout << BOOST_VERSION << '\n';
}
