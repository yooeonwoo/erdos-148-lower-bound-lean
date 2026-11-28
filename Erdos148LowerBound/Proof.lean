/-
Copyright 2026 Eonwoo Yoo.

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

public import Mathlib
public import Erdos148LowerBound.Defs

@[expose] public section

open Filter Real

/-!
# Erdős Problem 148: a double exponential lower bound for the number of representations of `1`

`Erdos148.F k` is the number of `k`-element sets of positive integers whose reciprocals sum to `1`.
This file proves `Erdos148.erdos_148.variants.lower_bound` (Konyagin, 2014):
`F k ≥ exp (exp ((log 2 * log 3 / 3 + o(1)) * k / log k))`.
The construction below reaches the constant `2 * (log 2)^2 / 3 > log 2 * log 3 / 3`, so the
statement is proved with `o = 0`.

## Outline of the proof

* **States.** A state is an identity `1 = ∑_{n ∈ T} 1/n + 1/N` whose *active* denominator is
  `N = act r m = 2^r * 21 * (2^m - 1)`. Writing `a = 2^r * 21` and `B = 2^m`, three identities move
  from one state to another at the price of a single new unit fraction:
  * pump, `(r, m) → (r + m, m)`: `1/(a(B-1)) = 1/(aB) + 1/(aB(B-1))`;
  * doubling, `(r + 1, m) → (r, 2m)`: `1/(2a(B-1)) = 1/(2a(B+1)) + 1/(a(B^2-1))`;
  * shift by `d ∈ {1, 2, 3}`, `(r + d, m) → (r, m + d)`:
    `1/(2^d a (B-1)) = 1/(2^d a (B-1)(2^d B-1)/(2^d-1)) + 1/(a (2^d B-1))`,
    a unit fraction because `2^d - 1 ∈ {1, 3, 7}` divides `21`.
* **Phase 1** (`Init`). Starting from `1 = 1/2 + 1/3 + 1/7 + 1/63 + 1/126`, pumps and doublings
  produce in `O(log R)` steps a state with `r ≥ R`; here every denominator is smaller than the
  active one, so all denominators are distinct.
* **Phase 2** (`Good`). Reading the base `4` digits of a number `v`, two doublings and at most one
  shift per digit lead to the exponent `m₀ * 4^L + v` with at most `3L` new fractions. All new
  denominators have pairwise different `2`-adic valuations, which keeps them distinct. Choosing
  `v` suitably the exponent becomes a multiple of `2^b * primorial x`; further doublings pad the
  number of terms to exactly `k - 2`.
* **Many prime factors.** If `2^b > x` and `2^b * primorial x ∣ M`, then `2^M - 1` has at least
  `2 ^ π(x)` distinct prime factors: for every set `A` of primes `≤ x` the value at `2` of the
  cyclotomic polynomial of index `n = 2^b * ∏ A` has a prime factor `q`; it divides
  `2^(n/2) + 1`, which forces `2^b ∣ ord_q(2) ∣ q - 1`, hence `q ∤ n` and `ord_q(2) = n`.
* **Counting.** For every divisor `d` of the odd part `W` of the active denominator `N = 2^r W`
  (`r ≥ 1`), `1/N = 1/(N + d) + 1/(N (1 + 2^r W/d))`, and the two new denominators avoid all the
  others for parity reasons. The products of the subsets of the primes found above give
  `2 ^ 2 ^ π(x)` representations with `k` terms. (Finiteness of the set of all representations is
  needed because `F` is defined through `Set.ncard`.)
* **Parameters.** The construction for `x` uses about `(3/2) log₂ (primorial x)` fractions. Taking
  `x` maximal with Chebyshev's `θ(x) ≤ (log 4 / 3) k - O(log k)`, the bounds
  `θ(k) ≥ k log 2 - o(k)` and `θ(x) ≤ π(x) log x` give `π(x) log 2 ≥ (2 (log 2)^2/3 - o(1)) k/log k`.
-/

namespace OMA.E148

section States

/-
## The states of the construction
-/


/-- The active denominator `2^r * 21 * (2^m - 1)` of a state of the construction. -/
def act (r m : ℕ) : ℕ := 2 ^ r * 21 * (2 ^ m - 1)

/-- Phase 1 states: `1 = ∑_{n ∈ T} 1/n + 1/act r m` with `c` further denominators, all of them
smaller than the active one. -/
def Init (c r m : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card = c ∧ (∀ n ∈ T, n ≠ 0 ∧ n < act r m) ∧
    ∑ n ∈ T, (1 : ℚ) / n + 1 / (act r m : ℚ) = 1

/-- Phase 2 states: `1 = ∑_{n ∈ T} 1/n + 1/act r m` with `c` further denominators, each of which is
either smaller than the fixed bound `N₀` or divisible by `2^(r+1)`; moreover `N₀ ≤ act r m`. -/
def Good (N₀ c r m : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card = c ∧ (∀ n ∈ T, n ≠ 0 ∧ (n < N₀ ∨ 2 ^ (r + 1) ∣ n)) ∧ N₀ ≤ act r m ∧
    ∑ n ∈ T, (1 : ℚ) / n + 1 / (act r m : ℚ) = 1

end States

section Finiteness

/-
## Finiteness of the set of representations with a given number of terms
-/


/-- For every `k` and every rational `q` there are only finitely many `k`-element sets of positive
integers whose reciprocals sum to `q`. -/
theorem sol_finite (k : ℕ) (q : ℚ) :
    {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = q}.Finite := by
  induction k generalizing q with
  | zero =>
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro S ⟨hS, -, -⟩
    exact Finset.card_eq_zero.mp hS
  | succ k ih =>
    by_cases hq : q ≤ 0
    · refine Set.finite_empty.subset ?_
      rintro S ⟨hS, h0, hsum⟩
      exfalso
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hpos : 0 < ∑ n ∈ S, (1 : ℚ) / n := by
        refine Finset.sum_pos (fun n hn => ?_) hne
        have hn0 : n ≠ 0 := fun h => h0 (h ▸ hn)
        positivity
      linarith
    · replace hq : 0 < q := not_le.mp hq
      set B : ℕ := ⌈((k : ℚ) + 1) / q⌉₊ with hB
      have key : ∀ S : Finset ℕ, S.card = k + 1 → ∑ n ∈ S, (1 : ℚ) / n = q →
          ∃ a ∈ S, a ≤ B := by
        intro S hS hsum
        by_contra hcon
        replace hcon : ∀ a ∈ S, B < a := fun a ha => not_le.mp (fun h => hcon ⟨a, ha, h⟩)
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hlt : ∑ n ∈ S, (1 : ℚ) / n < ∑ _n ∈ S, q / (k + 1) := by
          refine Finset.sum_lt_sum_of_nonempty hne (fun n hn => ?_)
          have hBn : (B : ℚ) < n := by exact_mod_cast hcon n hn
          have h1 : ((k : ℚ) + 1) / q ≤ B := Nat.le_ceil _
          have hnpos : (0 : ℚ) < n := lt_of_le_of_lt (Nat.cast_nonneg B) hBn
          have h2 : (k : ℚ) + 1 ≤ B * q := (div_le_iff₀ hq).mp h1
          have h3 : (k : ℚ) + 1 < n * q := lt_of_le_of_lt h2 (mul_lt_mul_of_pos_right hBn hq)
          rw [div_lt_div_iff₀ hnpos (by positivity)]
          linarith
        rw [Finset.sum_const, hS, nsmul_eq_mul] at hlt
        have hk : ((k + 1 : ℕ) : ℚ) * (q / (k + 1)) = q := by
          push_cast
          field_simp
        linarith
      refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (Finset.Icc 1 B))
        (fun a _ => (ih (q - 1 / a)).image (fun S' => insert a S'))) ?_
      rintro S ⟨hS, h0, hsum⟩
      obtain ⟨a, haS, haB⟩ := key S hS hsum
      have ha0 : a ≠ 0 := fun h => h0 (h ▸ haS)
      simp only [Set.mem_iUnion, Finset.coe_Icc, Set.mem_Icc, Set.mem_image, Set.mem_ofPred_eq,
        exists_prop]
      refine ⟨a, ⟨Nat.pos_of_ne_zero ha0, haB⟩, S.erase a, ⟨?_, ?_, ?_⟩, Finset.insert_erase haS⟩
      · rw [Finset.card_erase_of_mem haS, hS]
        rfl
      · exact fun h => h0 (Finset.mem_of_mem_erase h)
      · rw [← hsum, ← Finset.add_sum_erase S _ haS]
        ring

end Finiteness

section Chain

/-
## The chain of Egyptian fraction identities

A *state* is a representation `1 = ∑ n ∈ T, 1 / n + 1 / act r m`, where
`act r m = 2 ^ r * 21 * (2 ^ m - 1)` is the *active* denominator. Every step of the construction
splits the active unit fraction as `1 / act r m = 1 / e + 1 / act r' m'` and moves `e` into `T`.
Writing `B = 2 ^ m`, the steps are

* pump: `(r, m) → (r + m, m)` with `e = 2 ^ r * 21 * B`;
* double: `(r + 1, m) → (r, 2 * m)` with `e = 2 ^ (r + 1) * 21 * (B + 1)`;
* shift by `d = 1, 2, 3`: `(r + d, m) → (r, m + d)` with
  `e = 2 ^ (r + d) * h * (B - 1) * (2 ^ d * B - 1)`, where `21 = (2 ^ d - 1) * h`.

All of them are instances of `1 / (g * X) = 1 / (g * Y) + 1 / (g * Z)`, which holds as soon as
`Y * Z = X * Z + X * Y` (`chain_frac`).

In the first phase (`Init`) one alternates pump and double, starting from
`1 = 1/2 + 1/3 + 1/7 + 1/63 + 1/126`, and reaches a state whose second parameter is a power of two
and whose first parameter is large (`chain_init_reach`). In the second phase (`Good`) base `4`
digits are appended to the second parameter by two doublings and a shift (`chain_digits`), and
finally the number of denominators is adjusted by further doublings (`chain_pad`). The outcome is
`exists_good`.
-/


/- ### Arithmetic of the active denominator -/

/-- The active denominator once `2 ^ m` is written as `b + 1`. -/
theorem chain_act_eq {m b : ℕ} (hb : 2 ^ m = b + 1) (r : ℕ) : act r m = 2 ^ r * 21 * b := by
  rw [act, hb, Nat.add_sub_cancel]

/-- If `1 ≤ m` and `2 ^ m = b + 1` then `b` is odd. -/
theorem chain_odd_pred {m b : ℕ} (hm : 1 ≤ m) (hb : 2 ^ m = b + 1) : ¬ 2 ∣ b := by
  have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  rw [hb] at h2
  omega

/-- The splitting `1 / (g * X) = 1 / (g * Y) + 1 / (g * Z)`, valid as soon as
`Y * Z = X * Z + X * Y`. -/
theorem chain_frac {g X Y Z : ℕ} (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (h : Y * Z = X * Z + X * Y) :
    (1 : ℚ) / ((g * X : ℕ) : ℚ) = 1 / ((g * Y : ℕ) : ℚ) + 1 / ((g * Z : ℕ) : ℚ) := by
  have hg' : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hX' : (X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  have hY' : (Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hY.ne'
  have hZ' : (Z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hZ.ne'
  have h' : (Y : ℚ) * Z = X * Z + X * Y := by exact_mod_cast h
  push_cast
  field_simp
  linear_combination h'

/- ### The two kinds of steps -/

/-- One step of the first phase. The active denominator `g * X` is replaced by `g * Z` and the
new denominator `g * Y` lies strictly between the two, so that it is new and stays below the
active denominator. -/
theorem chain_init_ext {c r m r' m' g X Y Z : ℕ} (h : Init c r m) (hX : act r m = g * X)
    (hZ : act r' m' = g * Z) (hg : 0 < g) (hX0 : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hid : Y * Z = X * Z + X * Y) : Init (c + 1) r' m' := by
  obtain ⟨T, hT, hlt, hsum⟩ := h
  have hfrac := chain_frac hg hX0 (hX0.trans hXY) (hX0.trans (hXY.trans hYZ)) hid
  rw [← hX, ← hZ] at hfrac
  have h1 : act r m < g * Y := by rw [hX]; exact (Nat.mul_lt_mul_left hg).mpr hXY
  have h2 : g * Y < act r' m' := by rw [hZ]; exact (Nat.mul_lt_mul_left hg).mpr hYZ
  have heT : g * Y ∉ T := fun he => by
    have := (hlt _ he).2
    omega
  refine ⟨insert (g * Y) T, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem heT, hT]
  · intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact ⟨by omega, h2⟩
    · have := hlt n hn
      exact ⟨this.1, by omega⟩
  · rw [Finset.sum_insert heT]
    linear_combination hsum - hfrac

/-- One step of the second phase. The active denominator `g * X` is replaced by `g * Z`, which is
not smaller. The new denominator `g * Y = 2 ^ r * q` with `q` odd is at least the old active
denominator, hence at least `N₀`; it is divisible by `2 ^ (r' + 1)` but not by `2 ^ (r + 1)`, so
that it is new. -/
theorem chain_good_ext {N₀ c r m r' m' g X Y Z q : ℕ} (h : Good N₀ c r m) (hr : r' + 1 ≤ r)
    (hX : act r m = g * X) (hY : g * Y = 2 ^ r * q) (hq : ¬ 2 ∣ q) (hZ : act r' m' = g * Z)
    (hg : 0 < g) (hX0 : 0 < X) (hXY : X ≤ Y) (hXZ : X ≤ Z) (hid : Y * Z = X * Z + X * Y) :
    Good N₀ (c + 1) r' m' := by
  obtain ⟨T, hT, hinv, hN0, hsum⟩ := h
  have hfrac := chain_frac hg hX0 (hX0.trans_le hXY) (hX0.trans_le hXZ) hid
  rw [← hX, ← hZ] at hfrac
  have h1 : act r m ≤ g * Y := by rw [hX]; exact Nat.mul_le_mul_left g hXY
  have h2 : act r m ≤ act r' m' := by rw [hX, hZ]; exact Nat.mul_le_mul_left g hXZ
  have hndvd : ¬ 2 ^ (r + 1) ∣ g * Y := by
    rw [hY, pow_succ]
    exact fun hd => hq ((Nat.mul_dvd_mul_iff_left (by positivity)).mp hd)
  have heT : g * Y ∉ T := fun he => by
    rcases (hinv _ he).2 with h | h
    · omega
    · exact hndvd h
  refine ⟨insert (g * Y) T, ?_, ?_, hN0.trans h2, ?_⟩
  · rw [Finset.card_insert_of_notMem heT, hT]
  · intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · refine ⟨fun h0 => hndvd (by rw [h0]; exact dvd_zero _), Or.inr ?_⟩
      rw [hY]
      exact (pow_dvd_pow 2 hr).trans (dvd_mul_right _ _)
    · exact ⟨(hinv n hn).1, (hinv n hn).2.imp_right fun h => (pow_dvd_pow 2 (by omega)).trans h⟩
  · rw [Finset.sum_insert heT]
    linear_combination hsum - hfrac

/- ### The first phase -/

/-- Pump: `(r, m) → (r + m, m)`, with new denominator `2 ^ r * 21 * 2 ^ m`. -/
theorem chain_init_pump {c r m : ℕ} (hm : 2 ≤ m) (h : Init c r m) : Init (c + 1) (r + m) m := by
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ m = b + 1 := Nat.exists_eq_add_of_le' Nat.one_le_two_pow
  have h4 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hb3 : 3 ≤ b := by omega
  refine chain_init_ext (g := 2 ^ r * 21) (X := b) (Y := b + 1) (Z := (b + 1) * b) h
    (chain_act_eq hb r) ?_ (by positivity) (by omega) (by omega) ?_ (by ring)
  · rw [chain_act_eq hb, pow_add, hb]; ring
  · exact lt_mul_of_one_lt_right (by omega) (by omega)

/-- Double, first phase: `(r + 1, m) → (r, 2 * m)`, with new denominator
`2 ^ (r + 1) * 21 * (2 ^ m + 1)`. -/
theorem chain_init_double {c r m : ℕ} (hm : 2 ≤ m) (h : Init c (r + 1) m) :
    Init (c + 1) r (2 * m) := by
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ m = b + 1 := Nat.exists_eq_add_of_le' Nat.one_le_two_pow
  have h4 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hb3 : 3 ≤ b := by omega
  have hb' : 2 ^ (2 * m) = b * (b + 2) + 1 := by rw [pow_mul', hb]; ring
  refine chain_init_ext (g := 2 ^ r * 21) (X := 2 * b) (Y := 2 * (b + 2)) (Z := b * (b + 2)) h
    ?_ (chain_act_eq hb' r) (by positivity) (by omega) (by omega) ?_ (by ring)
  · rw [chain_act_eq hb, pow_succ]; ring
  · exact (Nat.mul_lt_mul_right (by omega)).mpr (by omega)

/-- The starting point `1 = 1/2 + 1/3 + 1/7 + 1/63 + 1/126`. -/
theorem chain_init_base : Init 4 1 2 := by
  have hact : act 1 2 = 126 := rfl
  refine ⟨{2, 3, 7, 63}, rfl, ?_, ?_⟩
  · intro n hn
    rw [hact]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  · rw [hact]
    norm_num [Finset.sum_insert]

/-- After `j` rounds of pump and double the second parameter is `2 ^ (j + 1)`, while the first
one is at least `2 ^ j`: one round takes `(r, m)` to `(r + m - 1, 2 * m)`. -/
theorem chain_init_reach (j : ℕ) : ∃ r, 2 ^ j ≤ r ∧ Init (4 + 2 * j) r (2 ^ (j + 1)) := by
  induction j with
  | zero => exact ⟨1, le_rfl, chain_init_base⟩
  | succ j ih =>
    obtain ⟨r, hr, h⟩ := ih
    have hj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hm : 2 ≤ 2 ^ (j + 1) := by omega
    have h1 := chain_init_pump hm h
    obtain ⟨s, hs⟩ : ∃ s, r + 2 ^ (j + 1) = s + 1 := ⟨r + 2 ^ (j + 1) - 1, by omega⟩
    rw [hs] at h1
    have h2 := chain_init_double hm h1
    have e1 : 4 + 2 * (j + 1) = 4 + 2 * j + 1 + 1 := by ring
    have e2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    refine ⟨s, ?_, ?_⟩
    · omega
    · rw [e1, e2]
      exact h2

/-- A first phase state is a second phase state for the bound `N₀ = act r m`. -/
theorem chain_init_good {c r m : ℕ} (h : Init c r m) : Good (act r m) c r m := by
  obtain ⟨T, hT, hlt, hsum⟩ := h
  exact ⟨T, hT, fun n hn => ⟨(hlt n hn).1, Or.inl (hlt n hn).2⟩, le_rfl, hsum⟩

/- ### The second phase -/

/-- Double, second phase: `(r + 1, m) → (r, 2 * m)`, with new denominator
`2 ^ (r + 1) * 21 * (2 ^ m + 1)`. -/
theorem chain_good_double {N₀ c r m : ℕ} (hm : 1 ≤ m) (h : Good N₀ c (r + 1) m) :
    Good N₀ (c + 1) r (2 * m) := by
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ m = b + 1 := Nat.exists_eq_add_of_le' Nat.one_le_two_pow
  have hodd : ¬ 2 ∣ b := chain_odd_pred hm hb
  have hb' : 2 ^ (2 * m) = b * (b + 2) + 1 := by rw [pow_mul', hb]; ring
  refine chain_good_ext (g := 2 ^ r * 21) (X := 2 * b) (Y := 2 * (b + 2)) (Z := b * (b + 2))
    (q := 21 * (b + 2)) h le_rfl ?_ ?_ (by omega) (chain_act_eq hb' r) (by positivity)
    (by omega) (by omega) ?_ (by ring)
  · rw [chain_act_eq hb, pow_succ]; ring
  · ring
  · rw [Nat.mul_comm 2 b]; exact Nat.mul_le_mul_left b (by omega)

/-- Shift by `d`, second phase: `(r + d, m) → (r, m + d)`, where `2 ^ d = D + 1` and
`D * h = 21` (so that `d` is `1`, `2` or `3`), with new denominator
`2 ^ (r + d) * h * (2 ^ m - 1) * (2 ^ (m + d) - 1)`. -/
theorem chain_good_shift {N₀ c r m d D h : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hD : 2 ^ d = D + 1)
    (hh : D * h = 21) (hg : Good N₀ c (r + d) m) : Good N₀ (c + 1) r (m + d) := by
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ m = b + 1 := Nat.exists_eq_add_of_le' Nat.one_le_two_pow
  have hodd : ¬ 2 ∣ b := chain_odd_pred hm hb
  have hb0 : 0 < b := by omega
  have hb' : 2 ^ (m + d) = ((D + 1) * b + D) + 1 := by rw [pow_add, hb, hD]; ring
  have hodd' : ¬ 2 ∣ (D + 1) * b + D := chain_odd_pred (by omega) hb'
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos (Dvd.intro h hh) (by norm_num)
  have hh0 : 0 < h := Nat.pos_of_dvd_of_pos (Dvd.intro_left D hh) (by norm_num)
  have hhodd : ¬ 2 ∣ h := fun h2 => absurd (h2.trans (Dvd.intro_left D hh)) (by norm_num)
  refine chain_good_ext (g := 2 ^ r * h) (X := (D + 1) * D * b)
    (Y := (D + 1) * b * ((D + 1) * b + D)) (Z := D * ((D + 1) * b + D))
    (q := h * b * ((D + 1) * b + D)) hg (by omega) ?_ ?_ ?_ ?_ (by positivity) (by positivity)
    ?_ ?_ (by ring)
  · rw [chain_act_eq hb, pow_add, hD, ← hh]; ring
  · rw [pow_add, hD]; ring
  · intro hq
    rcases (Nat.prime_two.dvd_mul).mp hq with hq | hq
    · rcases (Nat.prime_two.dvd_mul).mp hq with hq | hq
      · exact hhodd hq
      · exact hodd hq
    · exact hodd' hq
  · rw [chain_act_eq hb', ← hh]; ring
  · calc (D + 1) * D * b = (D + 1) * b * D := by ring
      _ ≤ (D + 1) * b * ((D + 1) * b + D) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · calc (D + 1) * D * b = D * ((D + 1) * b) := by ring
      _ ≤ D * ((D + 1) * b + D) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- Appending one base `4` digit `v` to `m`: two doublings, then a shift by `v` if `v ≠ 0`. -/
theorem chain_digit {N₀ c r m v : ℕ} (hm : 1 ≤ m) (hv : v < 4) (h : Good N₀ c (r + 5) m) :
    ∃ c' r', c' ≤ c + 3 ∧ r ≤ r' ∧ Good N₀ c' r' (4 * m + v) := by
  have h1 : Good N₀ (c + 1) (r + 4) (2 * m) := chain_good_double hm h
  have h2 : Good N₀ (c + 1 + 1) (r + 3) (2 * (2 * m)) := chain_good_double (by omega) h1
  have e : 2 * (2 * m) = 4 * m := by ring
  rw [e] at h2
  have hm4 : 1 ≤ 4 * m := by omega
  interval_cases v
  · exact ⟨c + 1 + 1, r + 3, by omega, by omega, h2⟩
  · exact ⟨c + 1 + 1 + 1, r + 2, by omega, by omega,
      chain_good_shift (d := 1) (D := 1) (h := 21) hm4 le_rfl rfl rfl h2⟩
  · exact ⟨c + 1 + 1 + 1, r + 1, by omega, by omega,
      chain_good_shift (d := 2) (D := 3) (h := 7) hm4 (by norm_num) rfl rfl h2⟩
  · exact ⟨c + 1 + 1 + 1, r, by omega, by omega,
      chain_good_shift (d := 3) (D := 7) (h := 3) hm4 (by norm_num) rfl rfl h2⟩

/-- Appending `L` base `4` digits, that is, any `v < 4 ^ L`, to `m`. -/
theorem chain_digits {N₀ m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    ∀ c r v : ℕ, v < 4 ^ L → Good N₀ c (r + 5 * L) m →
      ∃ c' r', c' ≤ c + 3 * L ∧ r ≤ r' ∧ Good N₀ c' r' (m * 4 ^ L + v) := by
  induction L with
  | zero =>
    intro c r v hv h
    have hv0 : v = 0 := by simpa using hv
    subst hv0
    exact ⟨c, r, by omega, le_rfl, by simpa using h⟩
  | succ L ih =>
    intro c r v hv h
    have hv4 : v / 4 < 4 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rwa [pow_succ] at hv
    have e1 : r + 5 * (L + 1) = r + 5 + 5 * L := by ring
    rw [e1] at h
    obtain ⟨c₁, r₁, hc₁, hr₁, h₁⟩ := ih c (r + 5) (v / 4) hv4 h
    have hM : 1 ≤ m * 4 ^ L + v / 4 :=
      (Nat.mul_pos hm (Nat.pow_pos (by norm_num))).trans_le (Nat.le_add_right _ _)
    obtain ⟨s, hs⟩ : ∃ s, r₁ = s + 5 := ⟨r₁ - 5, by omega⟩
    rw [hs] at h₁
    obtain ⟨c', r', hc', hr', h₂⟩ := chain_digit hM (Nat.mod_lt v (by norm_num)) h₁
    have e2 : m * 4 ^ (L + 1) + v = 4 * (m * 4 ^ L + v / 4) + v % 4 := by
      have e3 : m * 4 ^ (L + 1) = 4 * (m * 4 ^ L) := by ring
      have e4 := Nat.div_add_mod v 4
      omega
    refine ⟨c', r', by omega, by omega, ?_⟩
    rw [e2]
    exact h₂

/-- Padding: `j` further doublings. -/
theorem chain_pad {N₀ r : ℕ} (j : ℕ) :
    ∀ c m : ℕ, 1 ≤ m → Good N₀ c (r + j) m → Good N₀ (c + j) r (2 ^ j * m) := by
  induction j with
  | zero =>
    intro c m _ h
    simpa using h
  | succ j ih =>
    intro c m hm h
    have h1 : Good N₀ (c + 1) (r + j) (2 * m) := chain_good_double hm h
    have h2 := ih (c + 1) (2 * m) (by omega) h1
    have e1 : c + 1 + j = c + (j + 1) := by ring
    have e2 : 2 ^ j * (2 * m) = 2 ^ (j + 1) * m := by ring
    rwa [e1, e2] at h2

/- ### The main result -/

/-- For every `v < 4 ^ L` there is a second phase state with exactly `k - 2` denominators whose
second parameter is a multiple of `2 ^ (Nat.log 2 (6 * k) + 2) * 4 ^ L + v`, provided `k` is large
enough to pay for the `4 + 2 * (Nat.log 2 (6 * k) + 1)` denominators of the first phase and the at
most `3 * L` denominators of the digits. -/
theorem exists_good (k L v : ℕ) (hv : v < 4 ^ L)
    (hcost : 3 * L + 2 * Nat.log 2 (6 * k) + 8 ≤ k) :
    ∃ N₀ r m : ℕ, 1 ≤ r ∧ 1 ≤ m ∧ (2 ^ (Nat.log 2 (6 * k) + 2) * 4 ^ L + v) ∣ m ∧
      Good N₀ (k - 2) r m := by
  -- First phase: reach `m = 2 ^ (l + 2)` with `r₀ ≥ 2 ^ (l + 1) > 6 * k`, where `l = log₂ (6 k)`.
  obtain ⟨r₀, hr₀, hinit⟩ := chain_init_reach (Nat.log 2 (6 * k) + 1)
  have hk : 6 * k < 2 ^ (Nat.log 2 (6 * k) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hgood : Good (act r₀ (2 ^ (Nat.log 2 (6 * k) + 2))) (4 + 2 * (Nat.log 2 (6 * k) + 1)) r₀
      (2 ^ (Nat.log 2 (6 * k) + 2)) := chain_init_good hinit
  -- Second phase: append the `L` digits of `v`, which costs `5 * L` from the first parameter.
  obtain ⟨s, hs⟩ : ∃ s, r₀ = s + 5 * L := ⟨r₀ - 5 * L, by omega⟩
  rw [hs] at hgood
  obtain ⟨c', r', hc', hr', h₁⟩ := chain_digits Nat.one_le_two_pow L _ s v hv hgood
  -- Padding: `k - 2 - c'` further doublings bring the number of denominators to `k - 2`.
  obtain ⟨t, ht⟩ : ∃ t, r' = t + (k - 2 - c') := ⟨r' - (k - 2 - c'), by omega⟩
  rw [ht] at h₁
  have h₂ := chain_pad (k - 2 - c') c' _
    (Nat.succ_le_of_lt (Nat.add_pos_left (Nat.mul_pos (by positivity) (by positivity)) v)) h₁
  have e : c' + (k - 2 - c') = k - 2 := by omega
  rw [e] at h₂
  exact ⟨_, t, _, by omega, Nat.succ_le_of_lt (by positivity), dvd_mul_left _ _, h₂⟩

end Chain

section Counting

/-
## Splitting the active fraction in many ways
-/


/-- The splitting identity `1/(N+d) + 1/(N(1+2^r t)) = 1/N` for `N = 2^r d t`. -/
theorem final_split_sum (r d t : ℕ) (hd : d ≠ 0) (ht : t ≠ 0) :
    (1 : ℚ) / ((2 ^ r * (d * t) + d : ℕ) : ℚ) + 1 / ((2 ^ r * (d * t) * (1 + 2 ^ r * t) : ℕ) : ℚ)
      = 1 / ((2 ^ r * (d * t) : ℕ) : ℚ) := by
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have ht' : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  have h2 : ((2 : ℚ) ^ r) ≠ 0 := by positivity
  have h3 : ((2 : ℚ) ^ r * t + 1) ≠ 0 := by positivity
  have h4 : ((1 : ℚ) + 2 ^ r * t) ≠ 0 := by positivity
  have h5 : ((2 : ℚ) ^ r * (d * t) + d) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- From a state with `c` passive denominators, an active denominator `2^r * 21 * (2^m - 1)` with
`r ≥ 1`, and a set `Q` of primes dividing `2^m - 1`, we get `2^|Q|` representations of `1` with
`c + 2` terms. -/
theorem two_pow_card_le_F {N₀ c r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (h : Good N₀ c r m)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ∣ 2 ^ m - 1) :
    2 ^ Q.card ≤ Erdos148.F (c + 2) := by
  obtain ⟨T, hTc, hT, hN₀, hsum⟩ := h
  set W : ℕ := 21 * (2 ^ m - 1) with hW
  have hact : act r m = 2 ^ r * W := by rw [act, hW, mul_assoc]
  -- parity facts
  have hmer : Odd (2 ^ m - 1) :=
    Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.mpr ⟨even_two, by omega⟩) odd_one
  have hWodd : Odd W := (by decide : Odd 21).mul hmer
  have hWpos : 0 < W := hWodd.pos
  have hNeven : Even (act r m) := by
    rw [hact]
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right W
  have h2dvd : ∀ n : ℕ, 2 ^ (r + 1) ∣ n → Even n := fun n hn =>
    even_iff_two_dvd.mpr ((dvd_pow_self 2 (by omega)).trans hn)
  -- the divisor attached to a subset of `Q`
  have hdW : ∀ B ∈ Q.powerset, (∏ q ∈ B, q) ∣ W := by
    intro B hB
    have hBQ : B ⊆ Q := Finset.mem_powerset.mp hB
    exact (Finset.prod_primes_dvd (2 ^ m - 1) (fun q hq => (hQ q (hBQ hq)).1.prime)
      (fun q hq => (hQ q (hBQ hq)).2)).trans (Dvd.intro_left 21 rfl)
  set g : Finset ℕ → Finset ℕ := fun B =>
    insert (act r m + ∏ q ∈ B, q)
      (insert (act r m * (1 + 2 ^ r * (W / ∏ q ∈ B, q))) T) with hg
  -- facts about one subset
  have main : ∀ B ∈ Q.powerset,
      Odd (act r m + ∏ q ∈ B, q) ∧ Even (act r m * (1 + 2 ^ r * (W / ∏ q ∈ B, q))) ∧
      (act r m + ∏ q ∈ B, q) ∉ T ∧ (act r m * (1 + 2 ^ r * (W / ∏ q ∈ B, q))) ∉ T ∧
      (1 : ℚ) / ((act r m + ∏ q ∈ B, q : ℕ) : ℚ) +
          1 / ((act r m * (1 + 2 ^ r * (W / ∏ q ∈ B, q)) : ℕ) : ℚ) = 1 / (act r m : ℚ) := by
    intro B hB
    set d := ∏ q ∈ B, q with hd
    have hdd : d ∣ W := hdW B hB
    have hdt : d * (W / d) = W := Nat.mul_div_cancel' hdd
    set t := W / d with ht
    have hdodd : Odd d := Odd.of_dvd_nat hWodd hdd
    have hd0 : d ≠ 0 := hdodd.pos.ne'
    have ht0 : t ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at hdt
      omega
    have ho1 : Odd (act r m + d) := hNeven.add_odd hdodd
    have he2 : Even (act r m * (1 + 2 ^ r * t)) := hNeven.mul_right _
    refine ⟨ho1, he2, ?_, ?_, ?_⟩
    · intro hmem
      rcases (hT _ hmem).2 with hlt | hdv
      · omega
      · exact (Nat.not_even_iff_odd.mpr ho1) (h2dvd _ hdv)
    · intro hmem
      rcases (hT _ hmem).2 with hlt | hdv
      · have : act r m ≤ act r m * (1 + 2 ^ r * t) := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      · rw [hact, pow_succ, mul_assoc] at hdv
        have h2 : 2 ∣ W * (1 + 2 ^ r * t) := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdv
        have hodd : Odd (W * (1 + 2 ^ r * t)) := by
          refine hWodd.mul ?_
          rw [add_comm]
          exact ((Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right t).add_odd odd_one
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
    · have hN : act r m = 2 ^ r * (d * t) := by rw [hact, hdt]
      rw [hN]
      exact final_split_sum r d t hd0 ht0
  -- every `g B` is a representation with `c + 2` terms
  have hsub : g '' (↑Q.powerset : Set (Finset ℕ)) ⊆
      {S : Finset ℕ | S.card = c + 2 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
    rintro S ⟨B, hB, rfl⟩
    obtain ⟨ho1, he2, h1T, h2T, hs⟩ := main B (Finset.mem_coe.mp hB)
    have hne : act r m + ∏ q ∈ B, q ≠ act r m * (1 + 2 ^ r * (W / ∏ q ∈ B, q)) := by
      intro heq
      rw [heq] at ho1
      exact (Nat.not_even_iff_odd.mpr ho1) he2
    have h1 : (act r m + ∏ q ∈ B, q) ∉ insert (act r m * (1 + 2 ^ r * (W / ∏ q ∈ B, q))) T := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hne, h1T⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hg]
      simp only
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2T, hTc]
    · rw [hg]
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, ?_, fun h0 => (hT 0 h0).1 rfl⟩
      · exact (ho1.pos).ne
      · intro h0
        rw [← h0] at he2
        have hpos : 0 < act r m + ∏ q ∈ B, q := ho1.pos
        have hactpos : 0 < act r m := by rw [hact]; positivity
        have : 0 < act r m * (1 + 2 ^ r * (W / ∏ q ∈ B, q)) := by positivity
        omega
    · rw [hg]
      simp only
      rw [Finset.sum_insert h1, Finset.sum_insert h2T, ← add_assoc, hs, add_comm]
      exact hsum
  -- injectivity
  have hinj : Set.InjOn g (↑Q.powerset : Set (Finset ℕ)) := by
    intro B hB B' hB' hEq
    obtain ⟨ho1, -, h1T, -, -⟩ := main B (Finset.mem_coe.mp hB)
    obtain ⟨-, he2', -, -, -⟩ := main B' (Finset.mem_coe.mp hB')
    have hmem : (act r m + ∏ q ∈ B, q) ∈ g B' := by
      rw [← hEq, hg]
      exact Finset.mem_insert_self _ _
    rw [hg] at hmem
    simp only [Finset.mem_insert] at hmem
    have hprod : ∏ q ∈ B, q = ∏ q ∈ B', q := by
      rcases hmem with h1 | h2 | h3
      · omega
      · rw [h2] at ho1
        exact absurd he2' (Nat.not_even_iff_odd.mpr ho1)
      · exact absurd h3 h1T
    have hBp : ∀ p ∈ B, p.Prime := fun p hp => (hQ p (Finset.mem_powerset.mp hB hp)).1
    have hBp' : ∀ p ∈ B', p.Prime := fun p hp => (hQ p (Finset.mem_powerset.mp hB' hp)).1
    rw [← Nat.primeFactors_prod hBp, ← Nat.primeFactors_prod hBp', hprod]
  have hfin := sol_finite (c + 2) 1
  calc 2 ^ Q.card = Q.powerset.card := (Finset.card_powerset Q).symm
    _ = (↑Q.powerset : Set (Finset ℕ)).ncard := (Set.ncard_coe_finset _).symm
    _ = (g '' (↑Q.powerset : Set (Finset ℕ))).ncard := (Set.InjOn.ncard_image hinj).symm
    _ ≤ Erdos148.F (c + 2) := Set.ncard_le_ncard hsub hfin

end Counting

section Primes

/-
## Many prime divisors of `2^M - 1`

For every `x`, if `M` is a multiple of `2^(⌊log₂ x⌋ + 1) * primorial x`, then `2^M - 1` has at
least `2^π(x)` distinct prime divisors (`exists_primes`).

The primes come from the cyclotomic values `Φ_n(2)`.  Let `n = 2^b * e` where every prime factor
of `e` is smaller than `2^b`.  A prime `q` dividing `Φ_n(2)` cannot divide `n`: otherwise `q` is an
odd prime factor of `e`, so the order `o` of `2` modulo `q` satisfies `o ≤ q - 1 < 2^b`, hence the
power of two in `o` is at most `2^(b-1)` and `o ∣ n / 2`, contradicting `2^(n/2) ≡ -1 (mod q)`.
Therefore `2` is a primitive `n`-th root of unity modulo `q`, that is, its order is exactly `n`
(`prim_exists_orderOf`).  Distinct `n` give distinct `q`, and `q ∣ 2^M - 1` as soon as `n ∣ M`.
Taking `b = ⌊log₂ x⌋ + 1` and letting `e` run over the products of the `2^π(x)` sets of primes up
to `x` gives the claim.
-/


/-- The cyclotomic value `Φ_n(2)` divides `2^n - 1`. -/
theorem prim_eval_dvd_sub_one (n : ℕ) :
    (Polynomial.cyclotomic n ℤ).eval 2 ∣ 2 ^ n - 1 := by
  have h := Polynomial.eval_dvd (x := (2 : ℤ)) (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ)
  simpa using h

/-- The cyclotomic value `Φ_{2m}(2)` divides `2^m + 1`, because `(X^m - 1) * Φ_{2m}` divides
`X^(2m) - 1 = (X^m - 1) * (X^m + 1)`. -/
theorem prim_eval_dvd_add_one (m : ℕ) (hm : 1 ≤ m) :
    (Polynomial.cyclotomic (2 * m) ℤ).eval 2 ∣ 2 ^ m + 1 := by
  have hmem : m ∈ (2 * m).properDivisors :=
    Nat.mem_properDivisors.2 ⟨Dvd.intro_left 2 rfl, by omega⟩
  have h := Polynomial.eval_dvd (x := (2 : ℤ))
    (Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
  have h2 : ((2 : ℤ) ^ m - 1) * (Polynomial.cyclotomic (2 * m) ℤ).eval 2 ∣
      ((2 : ℤ) ^ m - 1) * (2 ^ m + 1) := by
    have e : ((2 : ℤ) ^ m - 1) * (2 ^ m + 1) = 2 ^ (2 * m) - 1 := by ring
    rw [e]
    simpa using h
  have hne : (2 : ℤ) ^ m - 1 ≠ 0 := by
    have h3 : (2 : ℤ) ^ 1 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    omega
  exact (mul_dvd_mul_iff_left hne).1 h2

/-- A divisor of `2^(c+1) * e` which is smaller than `2^(c+1)` already divides `2^c * e`. -/
theorem prim_dvd_half (c e o : ℕ) (ho : o ∣ 2 ^ (c + 1) * e) (hlt : o < 2 ^ (c + 1)) :
    o ∣ 2 ^ c * e := by
  rcases Nat.eq_zero_or_pos o with rfl | hpos
  · have h0 : 2 ^ (c + 1) * e = 0 := Nat.eq_zero_of_zero_dvd ho
    have he : e = 0 := by simpa using h0
    simp [he]
  · -- `gcd o 2^(c+1)` is a power of two not exceeding `o < 2^(c+1)`, so it divides `2^c`
    have hg : Nat.gcd o (2 ^ (c + 1)) ∣ 2 ^ c := by
      obtain ⟨j, hj, hgj⟩ :=
        (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right o (2 ^ (c + 1)))
      rw [hgj]
      apply Nat.pow_dvd_pow
      by_contra hjc
      have hjeq : j = c + 1 := by omega
      have hle : 2 ^ (c + 1) ≤ o := by
        apply Nat.le_of_dvd hpos
        rw [← hjeq, ← hgj]
        exact Nat.gcd_dvd_left _ _
      omega
    exact (Nat.dvd_gcd_mul_iff_dvd_mul.2 ho).trans (Nat.mul_dvd_mul_right hg e)

/-- If a prime `q` divides `Φ_n(2)` but not `n`, then `2` has order exactly `n` modulo `q`. -/
theorem prim_orderOf_eq (n q : ℕ) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hdvd : (q : ℤ) ∣ (Polynomial.cyclotomic n ℤ).eval 2) : orderOf (2 : ZMod q) = n := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (n : ZMod q) := NeZero.of_not_dvd (ZMod q) hqn
  have hroot : (Polynomial.cyclotomic n (ZMod q)).IsRoot 2 := by
    have h := Polynomial.eval_intCast_map (Int.castRingHom (ZMod q))
      (Polynomial.cyclotomic n ℤ) 2
    rw [Polynomial.map_cyclotomic_int] at h
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hdvd
    rw [Polynomial.IsRoot.def]
    simpa [h0] using h
  exact (Polynomial.isRoot_cyclotomic_iff.1 hroot).eq_orderOf.symm

/-- Key lemma: if all prime factors of `e` are below `2^b`, then there is a prime `q` such that
`2` has multiplicative order exactly `2^b * e` modulo `q`. -/
theorem prim_exists_orderOf (b e : ℕ) (hb : 1 ≤ b) (he : e ≠ 0)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ e → p < 2 ^ b) :
    ∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q) = 2 ^ b * e := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  -- write `n = 2^(c+1) * e = 2 * m` with `m = 2^c * e ≥ 1`
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ c * e = m := ⟨_, rfl⟩
  have hn : 2 ^ (c + 1) * e = 2 * m := by rw [← hm]; ring
  have hmpos : 1 ≤ m := by
    rw [← hm]
    exact Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero he)
  -- a prime factor `q` of `Φ_n(2)`
  have hgt : 1 < ((Polynomial.cyclotomic (2 * m) ℤ).eval 2).natAbs := by
    have h := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n := 2 * m) (q := 2)
      (by omega) (by norm_num)
    simpa using h
  obtain ⟨q, hqp, hqΦ⟩ :
      ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ (Polynomial.cyclotomic (2 * m) ℤ).eval 2 :=
    ⟨_, Nat.minFac_prime (ne_of_gt hgt), Int.natCast_dvd.2 (Nat.minFac_dvd _)⟩
  have : Fact q.Prime := ⟨hqp⟩
  -- `2^n = 1` and `2^(n/2) = -1` modulo `q`
  have h1 : (2 : ZMod q) ^ (2 * m) = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2
      (hqΦ.trans (prim_eval_dvd_sub_one (2 * m)))
    push_cast at h
    exact sub_eq_zero.1 h
  have h2 : (2 : ZMod q) ^ m = -1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2
      (hqΦ.trans (prim_eval_dvd_add_one m hmpos))
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  -- hence `q` is odd
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  have hneg : (-1 : ZMod q) ≠ 1 := by
    intro h
    apply h20
    have h3 : (1 : ZMod q) + 1 = 0 := by
      calc (1 : ZMod q) + 1 = 1 + (-1) := by rw [h]
        _ = 0 := add_neg_cancel 1
    simpa [one_add_one_eq_two] using h3
  -- and `q` does not divide `n`
  have hnd : ¬ q ∣ 2 * m := by
    intro hd
    have hqe : q ∣ e := by
      rw [← hn] at hd
      rcases hqp.dvd_mul.1 hd with h | h
      · have h0 : ((2 : ℕ) : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff 2 q).2 (hqp.dvd_of_dvd_pow h)
        exact absurd (by simpa using h0) h20
      · exact h
    have hlt : q < 2 ^ (c + 1) := hsmall q hqp hqe
    have ho1 : orderOf (2 : ZMod q) ∣ 2 ^ (c + 1) * e := by
      rw [hn]
      exact orderOf_dvd_of_pow_eq_one h1
    have ho2 : orderOf (2 : ZMod q) ≤ q - 1 :=
      Nat.le_of_dvd (by have := hqp.two_le; omega) (ZMod.orderOf_dvd_card_sub_one h20)
    have ho3 : orderOf (2 : ZMod q) ∣ m := by
      rw [← hm]
      exact prim_dvd_half c e _ ho1 (by have := hqp.two_le; omega)
    exact hneg (h2.symm.trans (orderOf_dvd_iff_pow_eq_one.1 ho3))
  refine ⟨q, hqp, ?_⟩
  rw [hn]
  exact prim_orderOf_eq (2 * m) q hqp hnd hqΦ

/-- For every `x` and every multiple `M` of `2^(⌊log₂ x⌋ + 1) * primorial x`, the number
`2^M - 1` has at least `2^π(x)` distinct prime divisors: one for each set `A` of primes up to `x`,
namely a prime modulo which `2` has order `2^(⌊log₂ x⌋ + 1) * ∏ p ∈ A, p`. -/
theorem exists_primes (x M : ℕ) (hM : 2 ^ (Nat.log 2 x + 1) * primorial x ∣ M) :
    ∃ Q : Finset ℕ, Q.card = 2 ^ Nat.primeCounting x ∧ ∀ q ∈ Q, q.Prime ∧ q ∣ 2 ^ M - 1 := by
  have hxb : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hprime : ∀ A ∈ (Nat.primesLE x).powerset, ∀ p ∈ A, p.Prime := fun A hA p hp =>
    Nat.prime_of_mem_primesLE (Finset.mem_powerset.1 hA hp)
  have hne : ∀ A ∈ (Nat.primesLE x).powerset, ∏ p ∈ A, p ≠ 0 := fun A hA =>
    Finset.prod_ne_zero_iff.2 fun p hp => (hprime A hA p hp).ne_zero
  -- for each set `A` of primes up to `x`, a prime `f A` with a prescribed order of `2`
  have key : ∀ A ∈ (Nat.primesLE x).powerset, ∃ q : ℕ, q.Prime ∧
      orderOf (2 : ZMod q) = 2 ^ (Nat.log 2 x + 1) * ∏ p ∈ A, p := by
    intro A hA
    refine prim_exists_orderOf _ _ (Nat.succ_pos _) (hne A hA) ?_
    intro p hp hpd
    have hmem : p ∈ (∏ p ∈ A, p).primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, hne A hA⟩
    rw [Nat.primeFactors_prod (hprime A hA)] at hmem
    exact lt_of_le_of_lt (Nat.mem_primesLE.1 (Finset.mem_powerset.1 hA hmem)).1 hxb
  choose! f hf using key
  refine ⟨(Nat.primesLE x).powerset.image f, ?_, ?_⟩
  · -- `f` is injective, since the order of `2` modulo `f A` determines `A`
    rw [Finset.card_image_of_injOn, Finset.card_powerset, Nat.primesLE_card_eq_primeCounting]
    intro A hA A' hA' hAA'
    have h1 : orderOf (2 : ZMod (f A)) = orderOf (2 : ZMod (f A')) :=
      congrArg (fun q : ℕ => orderOf (2 : ZMod q)) hAA'
    rw [(hf A hA).2, (hf A' hA').2] at h1
    have h2 : ∏ p ∈ A, p = ∏ p ∈ A', p := Nat.eq_of_mul_eq_mul_left (by positivity) h1
    calc A = (∏ p ∈ A, p).primeFactors := (Nat.primeFactors_prod (hprime A hA)).symm
      _ = (∏ p ∈ A', p).primeFactors := by rw [h2]
      _ = A' := Nat.primeFactors_prod (hprime A' hA')
  · -- the order of `2` modulo `f A` divides `M`
    intro q hq
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨(hf A hA).1, ?_⟩
    have hd : orderOf (2 : ZMod (f A)) ∣ M := by
      rw [(hf A hA).2]
      refine Dvd.dvd.trans (Nat.mul_dvd_mul_left _ ?_) hM
      rw [primorial_eq_prod_primesLE]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.1 hA)
    have hpow : (2 : ZMod (f A)) ^ M = 1 := orderOf_dvd_iff_pow_eq_one.1 hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [hpow, sub_self]

end Primes

section Discrete

/-
## The discrete lower bound `2 ^ 2 ^ π(x) ≤ F k`
-/


/-- If the construction attached to the primes up to `x` fits into `k` terms, then
`F k ≥ 2 ^ 2 ^ π(x)`. -/
theorem F_ge (k x : ℕ)
    (hcost : 3 * Nat.clog 4 (2 ^ (Nat.log 2 x + 1) * primorial x) + 2 * Nat.log 2 (6 * k) + 8 ≤ k) :
    2 ^ 2 ^ Nat.primeCounting x ≤ Erdos148.F k := by
  set M₂ := 2 ^ (Nat.log 2 x + 1) * primorial x with hM₂
  have hM₂pos : 0 < M₂ := Nat.mul_pos (by positivity) (primorial_pos x)
  set L := Nat.clog 4 M₂ with hL
  have hML : M₂ ≤ 4 ^ L := Nat.le_pow_clog (by norm_num) M₂
  set m₀ := 2 ^ (Nat.log 2 (6 * k) + 2) with hm₀
  set v := (M₂ - (m₀ * 4 ^ L) % M₂) % M₂ with hv
  have hvlt : v < 4 ^ L := lt_of_lt_of_le (Nat.mod_lt _ hM₂pos) hML
  have hdvd : M₂ ∣ m₀ * 4 ^ L + v := by
    rw [hv, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
    have h1 : (m₀ * 4 ^ L) % M₂ < M₂ := Nat.mod_lt _ hM₂pos
    rcases Nat.eq_zero_or_pos ((m₀ * 4 ^ L) % M₂) with h0 | h0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (a := M₂ - (m₀ * 4 ^ L) % M₂) (by omega)]
      rw [show (m₀ * 4 ^ L) % M₂ + (M₂ - (m₀ * 4 ^ L) % M₂) = M₂ by omega]
      exact Nat.mod_self _
  obtain ⟨N₀, r, m, hr, hm, hmd, hgood⟩ := exists_good k L v hvlt hcost
  obtain ⟨Q, hQc, hQ⟩ := exists_primes x m (hdvd.trans hmd)
  have h := two_pow_card_le_F hr hm hgood Q hQ
  rw [hQc] at h
  have hk : k - 2 + 2 = k := by omega
  rwa [hk] at h

end Discrete

section Analysis

/-
## Choice of the parameter `x` and the final asymptotic inequality
-/


/-
For a natural number `k` put
`Y k = log 4 / 3 * (k - 11 - 2 * log (6 * k) / log 2) - log (2 * k)`,
which for `k ≥ 1` equals `2 * log 2 / 3 * k - (29 * log 2 + 4 * log 3) / 3 - 7 / 3 * log k`.
Throughout this section `Y k` is written in the second, expanded form.

* `ana_cost`: if `1 ≤ x ≤ k` and `Chebyshev.theta x ≤ Y k`, then the cost inequality holds.
* `ana_Y_nonneg`, `ana_Y_lt_theta`: eventually `0 ≤ Y k < Chebyshev.theta k`.
* `ana_choose`: the last `x` with `Chebyshev.theta x ≤ Y k` satisfies `1 ≤ x < k`.
* `ana_final`: for this `x` the number `Nat.primeCounting x` is large enough.
* `eventually_exists_x`: the combination of these statements.
-/

/-- Eventually `B + C * log t ≤ A * t` for a real variable `t`, whenever `0 < A`. -/
theorem ana_lin_real (A B C : ℝ) (hA : 0 < A) :
    ∀ᶠ t : ℝ in Filter.atTop, B + C * Real.log t ≤ A * t := by
  have hc : 0 < A / (2 * (|C| + 1)) := by positivity
  filter_upwards [Real.isLittleO_log_id_atTop.bound hc, Filter.eventually_ge_atTop (0 : ℝ),
    Filter.eventually_ge_atTop (2 * B / A)] with t ht ht0 htB
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg ht0] at ht
  have h1 : C * Real.log t ≤ |C| * |Real.log t| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 : |C| * |Real.log t| ≤ |C| * (A / (2 * (|C| + 1)) * t) :=
    mul_le_mul_of_nonneg_left ht (abs_nonneg C)
  have h3 : |C| * (A / (2 * (|C| + 1)) * t) = |C| / (|C| + 1) * (A / 2 * t) := by
    field_simp
  have h4 : |C| / (|C| + 1) * (A / 2 * t) ≤ A / 2 * t :=
    mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have h5 : B ≤ A / 2 * t := by
    rw [div_le_iff₀ hA] at htB
    linarith
  linarith

/-- Eventually `B + C * log k ≤ A * k` for a natural variable `k`, whenever `0 < A`. -/
theorem ana_lin (A B C : ℝ) (hA : 0 < A) :
    ∀ᶠ k : ℕ in Filter.atTop, B + C * Real.log k ≤ A * k :=
  tendsto_natCast_atTop_atTop.eventually (ana_lin_real A B C hA)

/-- Eventually `2 * sqrt k * log k ≤ A * k`, whenever `0 < A`. -/
theorem ana_sqrt_log (A : ℝ) (hA : 0 < A) :
    ∀ᶠ k : ℕ in Filter.atTop, 2 * Real.sqrt k * Real.log k ≤ A * k := by
  have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (ana_lin_real A 0 4 hA)
  filter_upwards [h] with k hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0
  rw [Function.comp_apply, zero_add, Real.log_sqrt hk0] at hk
  calc 2 * Real.sqrt k * Real.log k = Real.sqrt k * (4 * (Real.log k / 2)) := by ring
    _ ≤ Real.sqrt k * (A * Real.sqrt k) := mul_le_mul_of_nonneg_left hk hs
    _ = A * (Real.sqrt k * Real.sqrt k) := by ring
    _ = A * k := by rw [hsq]

/-- `log 4 = 2 * log 2`. -/
theorem ana_log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- (E2), first half: the threshold `Y k` is eventually nonnegative. -/
theorem ana_Y_nonneg :
    ∀ᶠ k : ℕ in Filter.atTop,
      0 ≤ 2 * Real.log 2 / 3 * k - (29 * Real.log 2 + 4 * Real.log 3) / 3
        - 7 / 3 * Real.log k := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [ana_lin (2 * Real.log 2 / 3) ((29 * Real.log 2 + 4 * Real.log 3) / 3) (7 / 3)
    (by positivity)] with k hk
  linarith

/-- (E2), second half: the threshold `Y k` is eventually smaller than `Chebyshev.theta k`. -/
theorem ana_Y_lt_theta :
    ∀ᶠ k : ℕ in Filter.atTop,
      2 * Real.log 2 / 3 * k - (29 * Real.log 2 + 4 * Real.log 3) / 3 - 7 / 3 * Real.log k
        < Chebyshev.theta k := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  filter_upwards [ana_sqrt_log (Real.log 2 / 3) (by positivity), Filter.eventually_ge_atTop 1]
    with k hk hk1
  have hth := Chebyshev.theta_ge k
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hlk : 0 ≤ Real.log k := Real.log_nonneg hk1'
  have hlog : Real.log ((k : ℝ) + 1) ≤ Real.log 2 + Real.log k := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  linarith

/-- (E3) A discrete intermediate value statement: if `0 ≤ Y < Chebyshev.theta k`, then there is
`x` with `1 ≤ x < k` and `Chebyshev.theta x ≤ Y < Chebyshev.theta (x + 1)`. -/
theorem ana_choose (Y : ℝ) (hY : 0 ≤ Y) (k : ℕ) (hk : Y < Chebyshev.theta k) :
    ∃ x : ℕ, 1 ≤ x ∧ x + 1 ≤ k ∧ Chebyshev.theta x ≤ Y ∧
      Y < Chebyshev.theta ((x + 1 : ℕ) : ℝ) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, Chebyshev.theta_zero] at hk
    exact absurd hk (not_lt.mpr hY)
  | succ n ih =>
    by_cases hn : Y < Chebyshev.theta n
    · obtain ⟨x, hx1, hxn, hx, hx'⟩ := ih hn
      exact ⟨x, hx1, by omega, hx, hx'⟩
    · have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exfalso
          rw [zero_add, Nat.cast_one, Chebyshev.theta_one] at hk
          exact absurd hk (not_lt.mpr hY)
        · exact hpos
      exact ⟨n, hn1, le_refl _, not_lt.mp hn, hk⟩

/-- One step of `Chebyshev.theta` adds at most `log (x + 1)`. -/
theorem ana_theta_succ (x : ℕ) :
    Chebyshev.theta ((x + 1 : ℕ) : ℝ) ≤ Chebyshev.theta x + Real.log ((x + 1 : ℕ) : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    Nat.primesLE_succ]
  split_ifs with hp
  · rw [Finset.sum_insert (Nat.notMem_primesLE x)]
    linarith
  · have h := Real.log_natCast_nonneg (x + 1)
    linarith

/-- (E1) The cost bound: if `1 ≤ x ≤ k` and `Chebyshev.theta x ≤ Y k`, then the construction with
parameter `x` uses at most `k` denominators. -/
theorem ana_cost (x k : ℕ) (hx : 1 ≤ x) (hxk : x ≤ k)
    (hth : Chebyshev.theta x ≤
      2 * Real.log 2 / 3 * k - (29 * Real.log 2 + 4 * Real.log 3) / 3 - 7 / 3 * Real.log k) :
    3 * Nat.clog 4 (2 ^ (Nat.log 2 x + 1) * primorial x) + 2 * Nat.log 2 (6 * k) + 8 ≤ k := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hxk' : (x : ℝ) ≤ k := by exact_mod_cast hxk
  have hprim : (0 : ℝ) < primorial x := by exact_mod_cast primorial_pos x
  -- `Nat.log 2 (6 * k) * log 2 ≤ log (6 * k)`
  have ha : (Nat.log 2 (6 * k) : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log 3 + Real.log k := by
    have h1 : 2 ^ Nat.log 2 (6 * k) ≤ 6 * k := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℝ) ^ Nat.log 2 (6 * k)) ≤ 6 * k := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by norm_num) hk0.ne', hl6] at h3
    exact h3
  -- `Nat.log 2 x * log 2 ≤ log x ≤ log k`
  have hb : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log k := by
    have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℝ) ^ Nat.log 2 x) ≤ x := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    exact h3.trans (Real.log_le_log hx0 hxk')
  -- `4 ^ (L - 1) < M₂` for `M₂ = 2 ^ (Nat.log 2 x + 1) * primorial x` and `L = Nat.clog 4 M₂`
  have hM : 1 < 2 ^ (Nat.log 2 x + 1) * primorial x := by
    have h1 : 2 ≤ 2 ^ (Nat.log 2 x + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Nat.log 2 x + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 1 < 2 * 1 := by norm_num
      _ ≤ 2 ^ (Nat.log 2 x + 1) * primorial x := Nat.mul_le_mul h1 (primorial_pos x)
  have h1 := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) hM
  rw [Nat.pred_eq_sub_one] at h1
  generalize Nat.clog 4 (2 ^ (Nat.log 2 x + 1) * primorial x) = L at h1 ⊢
  have h2 : ((4 : ℝ) ^ (L - 1)) < 2 ^ (Nat.log 2 x + 1) * primorial x := by exact_mod_cast h1
  have h3 := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul (by positivity) hprim.ne', Real.log_pow, ana_log_four] at h3
  push_cast at h3
  have h4 : Chebyshev.theta x = Real.log (primorial x) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have h5 : (L : ℝ) ≤ ((L - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show L ≤ L - 1 + 1 by omega)
  have h6 : (L : ℝ) * (2 * Real.log 2) ≤ (((L - 1 : ℕ) : ℝ) + 1) * (2 * Real.log 2) :=
    mul_le_mul_of_nonneg_right h5 (by positivity)
  -- the real inequality, multiplied by `2 * log 2 = log 4`
  have hfin : ((3 * L + 2 * Nat.log 2 (6 * k) + 8 : ℕ) : ℝ) * (2 * Real.log 2)
      < (k : ℝ) * (2 * Real.log 2) := by
    push_cast
    linarith
  have h7 := lt_of_mul_lt_mul_right hfin (by positivity)
  exact_mod_cast h7.le

/-- The leading constant of (E4) is positive, because `3 < 4`. -/
theorem ana_const_pos : 0 < Real.log 2 * (2 * Real.log 2 - Real.log 3) / 3 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [ana_log_four] at h34
  have h : 0 < 2 * Real.log 2 - Real.log 3 := by linarith
  positivity

/-- The linear-versus-logarithmic inequality behind (E4). -/
theorem ana_final_lin :
    ∀ᶠ k : ℕ in Filter.atTop,
      Real.log 2 * (29 * Real.log 2 + 4 * Real.log 3) / 3
          + (10 * Real.log 2 / 3 - Real.log (Real.log 2)) * Real.log k
        ≤ Real.log 2 * (2 * Real.log 2 - Real.log 3) / 3 * k :=
  ana_lin _ _ _ ana_const_pos

/-- (E4) The final inequality: if `Y k < Chebyshev.theta (x + 1)` with `1 ≤ x < k`, then
`Nat.primeCounting x` is at least about `Y k / log k`, which is enough. -/
theorem ana_final (k x : ℕ) (hk : 2 ≤ k) (hx1 : 1 ≤ x) (hxk : x + 1 ≤ k)
    (hth : 2 * Real.log 2 / 3 * k - (29 * Real.log 2 + 4 * Real.log 3) / 3 - 7 / 3 * Real.log k
        < Chebyshev.theta ((x + 1 : ℕ) : ℝ))
    (hlin : Real.log 2 * (29 * Real.log 2 + 4 * Real.log 3) / 3
          + (10 * Real.log 2 / 3 - Real.log (Real.log 2)) * Real.log k
        ≤ Real.log 2 * (2 * Real.log 2 - Real.log 3) / 3 * k) :
    Real.exp (Real.log 2 * Real.log 3 / 3 * ((k : ℝ) / Real.log k)) ≤
        2 ^ Nat.primeCounting x * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hlk : 0 < Real.log k := Real.log_pos hk'
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hlx : Real.log x ≤ Real.log k :=
    Real.log_le_log hx0 (by exact_mod_cast (show x ≤ k by omega))
  have hlx1 : Real.log ((x + 1 : ℕ) : ℝ) ≤ Real.log k :=
    Real.log_le_log (by positivity) (by exact_mod_cast hxk)
  have hpi : Chebyshev.theta x ≤ Nat.primeCounting x * Real.log k :=
    (Chebyshev.theta_le_pi_mul_log x).trans (mul_le_mul_of_nonneg_left hlx (Nat.cast_nonneg _))
  have hsucc := ana_theta_succ x
  -- `Y k - log k < Nat.primeCounting x * log k`
  have hmain : 2 * Real.log 2 / 3 * k - (29 * Real.log 2 + 4 * Real.log 3) / 3
      - 7 / 3 * Real.log k - Real.log k < Nat.primeCounting x * Real.log k := by linarith
  have hrw : (2 : ℝ) ^ Nat.primeCounting x * Real.log 2
      = Real.exp (Nat.primeCounting x * Real.log 2 + Real.log (Real.log 2)) := by
    rw [Real.exp_add, Real.exp_log hl2, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hrw, Real.exp_le_exp, mul_div_assoc', div_le_iff₀ hlk]
  have h5 := mul_lt_mul_of_pos_left hmain hl2
  linarith

/-- For all large `k` there is an `x` whose construction fits into `k` denominators and for which
`2 ^ π(x) * log 2 ≥ exp (log 2 * log 3 / 3 * (k / log k))`. -/
theorem eventually_exists_x :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ x : ℕ,
      3 * Nat.clog 4 (2 ^ (Nat.log 2 x + 1) * primorial x) + 2 * Nat.log 2 (6 * k) + 8 ≤ k ∧
      Real.exp (Real.log 2 * Real.log 3 / 3 * ((k : ℝ) / Real.log k)) ≤
        2 ^ Nat.primeCounting x * Real.log 2 := by
  filter_upwards [ana_Y_nonneg, ana_Y_lt_theta, ana_final_lin, Filter.eventually_ge_atTop 2]
    with k h0 h1 h2 hk
  obtain ⟨x, hx1, hxk, hx, hx'⟩ := ana_choose _ h0 k h1
  exact ⟨x, ana_cost x k hx1 (by omega) hx, ana_final k x hk hx1 hxk hx' h2⟩

end Analysis

end OMA.E148

/-
## The main theorem
-/

/-- Konyagin's double exponential lower bound for Erdős Problem 148, with the error term `o = 0`. -/
theorem Erdos148LowerBound.erdos_148_lower_bound_proved :
    ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ k : ℕ in Filter.atTop,
      Real.exp (Real.exp ((Real.log 2 * Real.log 3 / 3 + o k) * ((k : ℝ) / Real.log k))) ≤
        Erdos148.F k := by
  refine ⟨fun _ => 0, Asymptotics.isLittleO_zero _ _, ?_⟩
  filter_upwards [OMA.E148.eventually_exists_x] with k hk
  obtain ⟨x, hcost, hx⟩ := hk
  have hF : ((2 : ℝ) ^ 2 ^ Nat.primeCounting x) ≤ (Erdos148.F k : ℝ) := by
    exact_mod_cast OMA.E148.F_ge k x hcost
  refine le_trans ?_ hF
  have h2 : (2 : ℝ) ^ 2 ^ Nat.primeCounting x
      = Real.exp (2 ^ Nat.primeCounting x * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_cast
  rw [h2, add_zero]
  exact Real.exp_le_exp.mpr hx
