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

public import Erdos148LowerBound

@[expose] public section

/-!
# Proved Solution

Supplies a complete, sorry-free Lean 4 proof of `Erdos148.erdos_148.variants.lower_bound`
matching `Challenge.lean` verbatim and using only the three standard Lean axioms (`propext`,
`Quot.sound`, `Classical.choice`).
-/

open Filter Real

namespace Erdos148

theorem erdos_148.variants.lower_bound :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ k : ℕ in atTop,
      exp (exp ((log 2 * log 3 / 3 + o k) * ((k : ℝ) / log k))) ≤ F k :=
  Erdos148LowerBound.erdos_148_lower_bound_proved

end Erdos148
