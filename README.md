# Littlewood's $L(1, \chi)$ Bounds and Effective Imaginary Quadratic Class Number Lower Bound via GRH (`C06`)

Self-contained pure-Mathlib Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization of:

1. **Littlewood's Theorem (1928) under GRH** (`Audit.littlewood_LFunction_one_bounds`):
   $$\exists c_1, c_2 > 0,\ \forall q \ge 3,\ \forall \chi \pmod q,\ \chi \ne 1 \implies \frac{c_1}{\log\log q} \le \|L(1, \chi)\| \le c_2 \log\log q.$$
2. **Effective Imaginary Quadratic Field Class Number Lower Bound under GRH** (`Audit.imaginary_quadratic_classNumber_lower_bound`):
   $$\exists c > 0,\ \forall K/\mathbb{Q}\ \text{imaginary quadratic},\quad h_K \ge \frac{c\sqrt{|\operatorname{discr} K|}}{\log\log|\operatorname{discr} K|}.$$

- **Upstream GRH formalization**: `lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, `grh-compact/src/Statements.lean`: `DirichletLNonvanishingRightOfHalf`, proved unconditionally by `grh-compact/src/Main.lean`: `LFunction_ne_zero_of_half_lt_re`, independently audited PASS at [`https://math.mit.edu/~drew/shortgrh/`](https://math.mit.edu/~drew/shortgrh/)).

## Proof Architecture

1. **`GRHDownstream/ComplexBounds.lean`**: Borel–Carathéodory, Cauchy derivative estimate, Hadamard three-circles.
2. **`GRHDownstream/DirichletLBounds.lean`**: Analytic continuation bounds, holomorphic $\log L(s,\chi)$ right of $\operatorname{Re}(s) = 1/2$, Littlewood's two-sided bounds on $L(\sigma, \chi)$ up to $\sigma = 1$.
3. **`GRHDownstream/QuadraticBasis.lean`**: Integral basis $\{1, \omega\}$ for $\mathcal{O}_K$ of every imaginary quadratic field $K$, fundamental discriminant properties ($D_K \le -3$, $D_K \equiv 0, 1 \pmod 4$, exact odd-prime and $p=2$ mod-8 structure), and explicit non-principal Kronecker character $\chi_K \pmod{|D_K|}$.
4. **`GRHDownstream/QuadraticDedekind.lean`**: Multiplicativity of ideal norm counting $a_K(n)$, prime-power splitting formulas (ramified, inert, split — including $p = 2$), $a_K(n) = \sum_{d \mid n} \chi_K(d)$, and the full Dedekind zeta factorization $\zeta_K(s) = \zeta(s) L(s, \chi_K)$ for $\operatorname{Re}(s) > 1$.
5. **`GRHDownstream/C06_LittlewoodClassNumber.lean`**: Combines $\zeta_K(s) = \zeta(s) L(s, \chi_K)$ with Mathlib's analytic class number formula (residue at $s = 1$, regulator $= 1$, $w_K \le 6$) to obtain $h_K = \frac{w_K \sqrt{|D_K|}}{2\pi} \|L(1, \chi_K)\| \ge \frac{c_1}{\pi} \frac{\sqrt{|D_K|}}{\log\log|D_K|}$.
6. **`Audit.lean`**: Exposes both theorems and enforces `#guard_msgs in #print axioms` strictly to `[propext, Classical.choice, Quot.sound]`.

## Verification

Run `./replay.sh` (or `lake build GRHDownstream Audit && lake env lean -DwarningAsError=true -DautoImplicit=false Audit.lean`). All modules compile against pure Mathlib `56a00585` with `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
