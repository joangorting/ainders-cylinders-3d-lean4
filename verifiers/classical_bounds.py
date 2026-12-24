#!/usr/bin/env python3
"""Classical congruent 3D circular cylinder packing upper bounds (requires NumPy + SciPy):
  - Inscribed k-ball Kepler bound (Hales 2005/2017)
  - Blichfeldt (1929) outer-parallel bound (analytically >= 1 for all h > 0)
  - Fejes Toth-Kuperberg (1993) refined Blichfeldt bound (analytically >= 1 for all h <= 4.36)
  - Kusner (2014) asymptotic slab bound pi/sqrt(12) + 5/h (trivial for h <= 53.7055)
"""
import math
import numpy as np
from scipy import integrate

pi = math.pi
s2 = math.sqrt(2.0)
lb = pi / math.sqrt(12.0)
print(f"Lower bound (parallel hex layers): pi/sqrt(12) = {lb:.9f}\n")

def ftk_w(rho):
    if rho <= 2.0 - s2:
        return 1.0
    elif rho <= 1.0:
        return 0.5 * (2.0 - rho) ** 2
    elif rho <= s2:
        return 1.0 - 0.5 * rho ** 2
    return 0.0

I1, _ = integrate.quad(lambda x: ftk_w(x) * 1.0, 0, s2, epsabs=1e-13, epsrel=1e-13)
I2, _ = integrate.quad(lambda x: ftk_w(x) * 2.0 * x, 0, s2, epsabs=1e-13, epsrel=1e-13)
I3, _ = integrate.quad(lambda x: ftk_w(x) * 3.0 * x ** 2, 0, s2, epsabs=1e-13, epsrel=1e-13)
I1_ex, I2_ex, I3_ex = 1.0, 29.0 / 6.0 - 8.0 * s2 / 3.0, 12.5 - 8.0 * s2
h_star_ftk = 1.0 + (1.0 - (2.0 / 3.0) * I3_ex) / (I2_ex - 1.0)
print(f"FTK moments (quad):  I1={I1:.9f}, I2={I2:.9f}, I3={I3:.9f}")
print(f"FTK moments (exact): I1={I1_ex:.9f}, I2={I2_ex:.9f}, I3={I3_ex:.9f}")
print(f"FTK exact analytic crossover: h* = {h_star_ftk:.9f}")
print(f"Kusner exact crossover:       h* = {5.0 / (1.0 - lb):.9f}")

J1, J2, J3 = 2.0 * s2 / 3.0, 1.0, 4.0 * s2 / 5.0
print(f"Blichfeldt moments:  J1={J1:.9f}, J2={J2:.9f}, J3={J3:.9f}\n")

print(f"{'h':>7s} | {'Vol':>7s} | {'Kepler':>8s} | {'FTK-cap':>8s} | {'FTK-opt-r':>10s} (r*)     | {'Blich-opt':>10s} | {'Kusner14':>8s}")
print("-" * 88)
for h in [0.1, 0.25, 0.5, 0.75, 0.9, 1.0, 1.1, 1.25, 1.5, 2.0, 3.0, 4.0, 4.36, 4.368, 4.37, 5.0, 10.0, 50.0, 100.0]:
    vol = pi * h / 4.0
    if h >= 1.0:
        k = int(math.floor(h))
        kep = (pi / math.sqrt(18.0)) * (vol / (k * pi / 6.0))
        alpha = h - 1.0
        ftk_cap = ((1.0 + 1.5 * alpha) / (I3_ex + 1.5 * I2_ex * alpha)) * (vol / (pi * (3.0 * alpha + 2.0) / 12.0))
    else:
        kep = (pi / math.sqrt(18.0)) * (vol / (pi * h ** 3 / 6.0))
        ftk_cap = float("inf")
    rmax = min(0.5, h / 2.0)
    rs = np.linspace(0.0, rmax, 10001)
    best_ftk = float("inf")
    best_r = 0.0
    best_bl = float("inf")
    for r in rs:
        R0 = 0.5 - r
        H0 = h - 2.0 * r
        V0 = pi * R0 ** 2 * H0
        S0 = 2.0 * pi * R0 * (R0 + H0)
        M0 = pi ** 2 * R0 + pi * H0
        Mt_ftk = V0 + S0 * r * I1_ex + M0 * r ** 2 * I2_ex + (4.0 * pi / 3.0) * r ** 3 * I3_ex
        Mt_bl  = V0 + S0 * r * J1    + M0 * r ** 2 * J2    + (4.0 * pi / 3.0) * r ** 3 * J3
        b_ftk = vol / Mt_ftk
        b_bl  = vol / Mt_bl
        if b_ftk < best_ftk:
            best_ftk = b_ftk
            best_r = r
        if b_bl < best_bl:
            best_bl = b_bl
    kus = lb + 5.0 / h
    print(f"{h:7.3f} | {vol:7.4f} | {kep:8.4f} | {ftk_cap:8.4f} | {best_ftk:10.6f} ({best_r:.4f}) | {best_bl:10.6f} | {kus:8.4f}")
