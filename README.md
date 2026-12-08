# Laguerre Derivative Sonine Barriers (`mo-109906`)

Constructive `Init`-only Lean 4.36.0 proofs, AST-pure exact-$\mathbb{Z}/\mathbb{Q}$ root-isolation certificates (`C01–C16`), and high-precision figures resolving `mo-109906` / open step `mo-109906.R1.H3` for generalized Laguerre polynomials $L_n^{(1)}(x)$.

## Main Results
- **Resolution of `mo-109906.R1.H3`:** Exact cleared Sonine–Pólya Lyapunov energy $\Theta_n(x) = (L_n^{(1)}{}'(x))^2 + \frac{n}{x} L_n^{(1)}(x)^2$ satisfies $\Theta_n'(x) = \frac{2(x-2)}{x}(L_n^{(1)}{}'(x))^2 - \frac{n}{x^2} L_n^{(1)}(x)^2 \le 0$ on $(0, 2]$, proving $|L_n^{(1)}{}'(c)| \le |L_n^{(1)}{}'(a)|$ for all roots $0 < a \le c \le 2$.
- **Harmonic Mean Rigidity (`HM = 2`):** Vieta coefficients of $P_n(x) = n! L_n^{(1)}(x)$ force $\sum_{i=1}^n 1/r_i = n/2$, explaining why $x = 2$ is the exact harmonic mean and critical Sonine threshold.
- **Sharp Derivative Ceiling:** $8 (L_n^{(1)}{}'(r))^4 \ge (n+1)^3$ across all $210$ isolated roots ($n = 1 \dots 20$) with unique equality at $(n, r) = (1, 2)$ ($K = 1/\sqrt{8}$).
