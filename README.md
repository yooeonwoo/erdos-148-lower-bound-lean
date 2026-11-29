# Erdős Problem 148: Double Exponential Lower Bound for Egyptian Fraction Representations of 1 in Lean 4

A complete, sorry-free Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of the double exponential lower bound on the number $F(k)$ of $k$-term Egyptian fraction representations of $1$ (Erdős Problem 148; S. V. Konyagin, 2014):

> **Theorem (`Erdos148.erdos_148.variants.lower_bound`).**
> There exists $o : \mathbb{N} \to \mathbb{R}$ with $o(k) = o(1)$ as $k \to \infty$ such that eventually
> $$F(k) \geq \exp\left(\exp\left(\left(\frac{(\log 2)(\log 3)}{3} + o(k)\right) \frac{k}{\log k}\right)\right).$$

Because the construction's leading asymptotic exponent constant $\frac{2 (\log 2)^2}{3} \approx 0.320$ strictly exceeds Konyagin's constant $\frac{(\log 2)(\log 3)}{3} \approx 0.254$, the final asymptotic estimates absorb all lower-order error terms into the positive gap between these two constants, proving the stated bound at Konyagin's constant $\frac{(\log 2)(\log 3)}{3}$ unconditionally with $o \equiv 0$.

## Exact Upstream Correspondence

`Challenge.lean` reproduces `Erdos148.F` and `Erdos148.erdos_148.variants.lower_bound` verbatim in namespace and type from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/148.lean).

## Proof Architecture (`Erdos148LowerBound/Proof.lean`, 1,077 lines)

1. **Active-Denominator Egyptian Fraction Chains (`OMA.E148`):** Tracks identities $1 = \sum_{n \in T} \frac{1}{n} + \frac{1}{N}$ with active denominator $N = 2^r \cdot 21 \cdot (2^m - 1)$ using three one-step identities: pump $(r, m) \to (r + m, m)$, doubling $(r + 1, m) \to (r, 2m)$, and base-$4$ shift $d \in \{1, 2, 3\}$ $(r + d, m) \to (r, m + d)$ (valid because $2^d - 1 \in \{1, 3, 7\} \mid 21$). Distinctness is maintained by ordering in Phase 1 and pairwise distinct $2$-adic valuations in Phase 2, building an exponent $M$ divisible by $2^b \cdot \operatorname{primorial}(x)$ in $\le 3 \lceil \log_4(2^b \operatorname{primorial}(x)) \rceil + 2 \lfloor \log_2(6k) \rfloor + 8$ terms.
2. **Cyclotomic Prime-Divisor Lower Bound (No Zsigmondy Needed):** When $2^b > x$ and $2^b \cdot \operatorname{primorial}(x) \mid M$, for every subset $A$ of primes $\le x$, any prime divisor $q$ of $\Phi_{2^b \prod A}(2)$ divides $2^{n/2} + 1$, forcing $2^b \mid \operatorname{ord}_q(2) \mid q - 1$, hence $q \nmid n$ and $\operatorname{ord}_q(2) = n$. This yields at least $2^{\pi(x)}$ distinct odd prime factors of $2^M - 1$.
3. **Divisor Splitting & Finiteness:** Splitting the active denominator $N = 2^r W$ via $\frac{1}{N} = \frac{1}{N + d} + \frac{1}{N(1 + 2^r W / d)}$ over products $d$ of subsets of these primes yields $2^{2^{\pi(x)}}$ distinct $k$-element representations. Finiteness of the set of all $k$-term representations is also proved so `Set.ncard` gives the true cardinality.
4. **Asymptotic Parameter Selection (`Analysis`):** Choosing the maximal $x$ with Chebyshev's $\theta(x) \le \frac{\log 4}{3} k - O(\log k)$ and applying Mathlib's Chebyshev bounds (`Chebyshev.theta_ge`, `theta_le_pi_mul_log`) establishes $2^{\pi(x)} \log 2 \ge \exp\!\left(\frac{\log 2 \cdot \log 3}{3} \frac{k}{\log k}\right)$ for all sufficiently large $k$.

## Verification

- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc2` / Mathlib `v4.35.0-rc2`
- **Axioms:** Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`); zero `sorry`, zero `native_decide`
- **Independent checks:** `lake build`, `leanchecker`, `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb`, and Palomar Comparator (`nanoda` + `con-ron`)

## References

- S. V. Konyagin, *Double exponential lower bound for the number of representations of unity by Egyptian fractions*, Math. Notes **95** (2014), 277–281, https://doi.org/10.1134/S0001434614010295.
- C. Elsholtz and S. Planitzer, *Sums of four and more unit fractions and approximate parametrizations*, Bull. Lond. Math. Soc. **53** (2021), 695–709, https://doi.org/10.1112/blms.12451.
- Erdős Problems, Problem 148, https://www.erdosproblems.com/148.

## License

Apache-2.0 (see `LICENSE`).
