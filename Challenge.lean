/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Erdős Problem 148: Double Exponential Lower Bound for Egyptian Fraction Representations of 1

Let $F(k)$ denote the number of $k$-element sets of positive integers whose reciprocals sum to $1$.
S. V. Konyagin (2014) proved the double exponential lower bound
$$F(k) \geq \exp\left(\exp\left(\left(\frac{(\log 2)(\log 3)}{3} + o(1)\right)
\frac{k}{\log k}\right)\right) \quad (k \to \infty).$$

This file reproduces `Erdos148.F` and `Erdos148.erdos_148.variants.lower_bound` verbatim in
namespace and type from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/148.lean`).

*References:*
- S. V. Konyagin, *Double exponential lower bound for the number of representations of unity by
  Egyptian fractions*, Math. Notes **95** (2014), 277–281,
  https://doi.org/10.1134/S0001434614010295.
- C. Elsholtz and S. Planitzer, *Sums of four and more unit fractions and approximate
  parametrizations*, Bull. Lond. Math. Soc. **53** (2021), 695–709.
- Erdős Problems, Problem 148, https://www.erdosproblems.com/148.
-/

open Filter Real

namespace Erdos148

/-- `F k` is the number of solutions to $1 = \frac{1}{n_1} + \cdots + \frac{1}{n_k}$ with
$1 \leq n_1 < \cdots < n_k$, that is, the number of $k$-element sets of positive integers whose
reciprocals sum to $1$. -/
noncomputable def F (k : ℕ) : ℕ :=
  {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard

/-- Konyagin's (2014) double exponential lower bound for `Erdos148.F`. -/
theorem erdos_148.variants.lower_bound :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ k : ℕ in atTop,
      exp (exp ((log 2 * log 3 / 3 + o k) * ((k : ℝ) / log k))) ≤ F k := by
  sorry

end Erdos148
