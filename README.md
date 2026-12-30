# Littlewood's $L(1, \chi)$ Bounds and Effective Imaginary Quadratic Class Number Lower Bound under GRH (`C06`)

Self-contained pure-Mathlib Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization of Littlewood's (1928) sharp two-sided GRH bounds on $L(1, \chi)$ and the effective lower bound on class numbers of imaginary quadratic fields.

- **Challenge statements**: [`Challenge.lean`](Challenge.lean) states `GRHDownstream.littlewood_LFunction_one_bounds_of_GRH` and `GRHDownstream.imaginary_quadratic_classNumber_lower_bound_of_GRH` explicitly conditioned on `GRHDownstream.DirichletLNonvanishingRightOfHalf`.
- **Upstream GRH alignment**: `GRHDownstream.DirichletLNonvanishingRightOfHalf` is definitionally equal (`rfl`) to `DirichletLNonvanishingRightOfHalf` in `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/src/Statements.lean`), proved unconditionally by `LFunction_ne_zero_of_half_lt_re` and independently audited at [`https://math.mit.edu/~drew/shortgrh/`](https://math.mit.edu/~drew/shortgrh/).

## Proof Architecture

1. **`GRHDownstream/ComplexBounds.lean`**: Borel–Carathéodory, Cauchy derivative estimate, Hadamard three-circles.
2. **`GRHDownstream/DirichletLBounds.lean`**: Holomorphic logarithm of $L(s,\chi)$ right of $\operatorname{Re}(s)=1/2$ and Littlewood's two-sided bounds on $L(\sigma, \chi)$ up to $\sigma = 1$.
3. **`GRHDownstream/QuadraticBasis.lean`**: Integral basis $\{1, \omega\}$ for $\mathcal{O}_K$ of every imaginary quadratic field $K$, fundamental discriminant properties, and explicit non-principal Kronecker character $\chi_K \pmod{|D_K|}$.
4. **`GRHDownstream/QuadraticDedekind.lean`**: Multiplicativity of ideal norm counts, prime-power splitting formulas (including $p=2$), and Dedekind zeta factorization $\zeta_K(s) = \zeta(s) L(s, \chi_K)$ for $\operatorname{Re}(s) > 1$.
5. **`GRHDownstream/C06_LittlewoodClassNumber.lean`**: Residue matching with Mathlib's analytic class number formula (regulator $= 1$, $w_K \le 6$) yielding $h_K \ge \frac{c_1}{\pi} \frac{\sqrt{|D_K|}}{\log\log|D_K|}$.
6. **`Challenge.lean` / `Solution.lean` / `comparator.json`**: Palomar-compliant Challenge/Solution pair verified by `lake comparator` with Lean's kernel, `nanoda_bin`, and `con-ron`.

## Verification

```bash
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```
