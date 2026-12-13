/-
  Formal Proof of OEIS A262260 in Pure Lean 4 (no external dependencies)
  ======================================================================

  OEIS A262260: Number of triangles formed by the positions of odd numbers
  in the first n rows of Pascal's triangle (0-indexed rows 0..n).

  Authors of A262260: Emmanuele Villa (and Riccardo Perego, 2012 paper).

  What this file proves
  ---------------------
  Starting directly from the combinatorial definition of triangles in
  Pascal's triangle modulo 2 (matching the original definition and C++ code),
  this file formally proves all three equivalent formulas for A262260:

  1. Simplified recurrence (n >= 1):
       a(n) = a(n - 1) + A001316(n) - A001316(n + 1) / 2

  2. Closed form via A006046 (n >= 0):
       a(n) = (A006046(n + 1) - A001316(n + 1) + 1) / 2

  3. Original OEIS recurrence (corrected):
       a(0) = 0, a(1) = 1, and for n > 1:
       a(n) = a(n - 1) + A + B + C - D
     where
       A = A001316(n - 1)                     if n % 2 = 1, else 0
       B = A001316(n - 3)                     if n % 4 = 3, else 0
       C = B - 1                              if n % 8 = 7, else 0
       D = A088512(n + 1)
         = A001316((n + 1 - m) / 8) - 1       if n % 8 = 7, else 0
     with m = highest power of 2 <= n + 1.

  High-level proof roadmap (how to read this file)
  ------------------------------------------------
  - Section 1 (Pascal's Triangle & Lucas's Theorem mod 2):
      Proves that C(n, k) is odd iff every 1-bit of k is also a 1-bit of n,
      written bitwise as `(k &&& n) = k`.
  - Section 2 (Bitwise Helpers):
      Translates `(k &&& n) = k` into the carry-free disjointness form
      `k <= n ∧ (k &&& (n - k)) = 0`, plus basic properties of bit-flipping
      when adding/subtracting powers of 2.
  - Section 3 (Characterization of Valid Triangles):
      Defines a valid triangle `isTriangle i j d` (top vertex `(i, j)`,
      side length `d >= 1`, base on row `n = i + d`, all three sides odd).
      Proves the central theorem `isTriangle_iff`:
        a triangle with base on row `n` is valid iff
        `d = 2^k - 1` for some `1 <= k <= v2(n + 1)` (where `v2(n + 1)` is the
        number of trailing 1-bits of `n`) and `j` is a bitwise submask of `n - d`.
  - Section 4 (Counting Triangles on Row n):
      Counts bitwise submasks (`2^(popcount x)`), sums over `k = 1..v2(n + 1)`
      using a geometric series, and proves:
        `deltaComb n = A001316(n) - A001316(n + 1) / 2`.
  - Section 5 (Main OEIS Theorems):
      Derives Formula 1 directly from `deltaComb_eq`, telescopes it to obtain
      Formula 2 (closed form with A006046), and splits `n mod 8` into cases to
      prove Formula 3 (the original A + B + C - D recurrence) and the identity
      `D = A088512(n + 1)`.

  How to verify
  -------------
  With Lean 4 installed (no Mathlib or Lake project required):
      lean A262260.lean
  Exit code 0 with no output means the Lean kernel verified every theorem.
-/

namespace A262260

/-!
## 1. Pascal's Triangle and Lucas's Theorem (mod 2)

Goal of this section:
  Establish `choose_odd_iff_and`: the binomial coefficient `C(n, k)` is odd
  if and only if `(k &&& n) = k` (in binary, `k` is a submask of `n`).

We prove this from scratch using only Pascal's recurrence:
  1. First, applying Pascal's identity twice gives the mod-2 identity
     `C(n+2, k+2) ≡ C(n, k) + C(n, k+2) (mod 2)` because the middle term
     `2 * C(n, k+1)` vanishes modulo 2.
  2. By induction on `a`, this gives the even-row half of Lucas's theorem:
     `C(2a, 2c) ≡ C(a, c)` and `C(2a, 2c+1) ≡ 0 (mod 2)`.
  3. One more step of Pascal's identity handles odd rows `2a + 1`, giving
     the full Lucas recurrence `C(n, k) ≡ C(n/2, k/2) * C(n%2, k%2) (mod 2)`.
  4. Strong induction on `n` converts this into the bit-by-bit condition.
-/

/-- Binomial coefficient `C(n, k)` (row `n`, column `k`, both 0-indexed),
    defined recursively by Pascal's identity. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- The leftmost entry of every row in Pascal's triangle is 1: `C(n, 0) = 1`. -/
theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

/-- Entries outside Pascal's triangle are 0: if `n < k`, then `C(n, k) = 0`. -/
theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

/-- Two-step Pascal identity mod 2: `C(n+2, k+2) ≡ C(n, k) + C(n, k+2) (mod 2)`. -/
theorem choose_add_two_mod_two (n k : Nat) :
    choose (n + 2) (k + 2) % 2 = (choose n k + choose n (k + 2)) % 2 := by
  have h : choose (n + 2) (k + 2) = choose n k + 2 * choose n (k + 1) + choose n (k + 2) := by
    change choose (n + 1) (k + 1) + choose (n + 1) (k + 2) = _
    change (choose n k + choose n (k + 1)) + (choose n (k + 1) + choose n (k + 2)) = _
    omega
  rw [h]
  omega

/-- Lucas's theorem mod 2 for even row `2 * a`:
    - `C(2a, 2c) ≡ C(a, c) (mod 2)`
    - `C(2a, 2c + 1) ≡ 0 (mod 2)` -/
theorem choose_two_mul_mod_two (a : Nat) :
    (∀ c, choose (2 * a) (2 * c) % 2 = choose a c % 2) ∧
    (∀ c, choose (2 * a) (2 * c + 1) % 2 = 0) := by
  induction a with
  | zero =>
    constructor
    · intro c
      cases c with
      | zero => rfl
      | succ c' =>
        have h1 : 2 * 0 = 0 := rfl
        have h2 : 2 * (c' + 1) = (2 * c' + 1) + 1 := by omega
        rw [h1, h2]
        rfl
    · intro c
      have h1 : 2 * 0 = 0 := rfl
      rw [h1]
      rfl
  | succ a ih =>
    rcases ih with ⟨ih_even, ih_odd⟩
    constructor
    · intro c
      cases c with
      | zero => simp [choose]
      | succ c =>
        have h1 : 2 * (a + 1) = 2 * a + 2 := by omega
        have h2 : 2 * (c + 1) = 2 * c + 2 := by omega
        rw [h1, h2, choose_add_two_mod_two]
        have h3 : choose (2 * a) (2 * c) % 2 = choose a c % 2 := ih_even c
        have h4 : choose (2 * a) (2 * c + 2) % 2 = choose a (c + 1) % 2 := by
          have := ih_even (c + 1)
          simpa [Nat.mul_add] using this
        simp only [choose]
        omega
    · intro c
      cases c with
      | zero =>
        have h1 : 2 * (a + 1) = 2 * a + 2 := by omega
        have h2 : 2 * 0 + 1 = 1 := rfl
        rw [h1, h2]
        have h3 : choose (2 * a + 2) 1 = 2 + choose (2 * a) 1 := by
          change choose (2 * a + 1) 0 + choose (2 * a + 1) 1 = _
          change 1 + (choose (2 * a) 0 + choose (2 * a) 1) = _
          rw [choose_zero_right]
          omega
        rw [h3]
        have h4 : choose (2 * a) 1 % 2 = 0 := ih_odd 0
        omega
      | succ c =>
        have h1 : 2 * (a + 1) = 2 * a + 2 := by omega
        have h2 : 2 * (c + 1) + 1 = (2 * c + 1) + 2 := by omega
        rw [h1, h2, choose_add_two_mod_two]
        have h3 := ih_odd c
        have h4 := ih_odd (c + 1)
        have h5 : (2 * c + 1) + 2 = 2 * (c + 1) + 1 := by omega
        rw [h5]
        omega

/-- Full Lucas's theorem mod 2: `C(n, k) % 2 = (C(n/2, k/2) * C(n%2, k%2)) % 2`. -/
theorem lucas_mod_two (n k : Nat) :
    choose n k % 2 = (choose (n / 2) (k / 2) * choose (n % 2) (k % 2)) % 2 := by
  have hev := (choose_two_mul_mod_two (n / 2)).1
  have hodd := (choose_two_mul_mod_two (n / 2)).2
  have hn_div : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  have hk_div : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hn] at hn_div ⊢; rw [hk] at hk_div ⊢
    rw [Nat.add_zero] at hn_div hk_div
    rw [choose_zero_right, Nat.mul_one]
    have h0 := hev (k / 2)
    rwa [← hn_div, ← hk_div] at h0
  · rw [hn] at hn_div ⊢; rw [hk] at hk_div ⊢
    rw [Nat.add_zero] at hn_div
    have hc : choose 0 1 = 0 := rfl
    rw [hc, Nat.mul_zero, Nat.zero_mod]
    have h0 := hodd (k / 2)
    rwa [← hn_div, ← hk_div] at h0
  · rw [hn] at hn_div ⊢; rw [hk] at hk_div ⊢
    rw [Nat.add_zero] at hk_div
    rw [choose_zero_right, Nat.mul_one]
    cases hq : k / 2 with
    | zero =>
      rw [hq] at hk_div
      simp only [Nat.mul_zero] at hk_div
      rw [hk_div, choose_zero_right, choose_zero_right]
    | succ q =>
      rw [hq] at hk_div
      have h2 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
      have hlhs : choose (2 * (n / 2) + 1) (2 * (q + 1)) =
          choose (2 * (n / 2)) (2 * q + 1) + choose (2 * (n / 2)) (2 * (q + 1)) := by
        rw [h2]
        simp only [choose]
      have ho := hodd q
      have he := hev (q + 1)
      rw [← hn_div, ← hk_div] at hlhs
      rw [← hk_div] at he
      rw [hlhs]
      omega
  · rw [hn] at hn_div ⊢; rw [hk] at hk_div ⊢
    have hc : choose 1 1 = 1 := rfl
    rw [hc, Nat.mul_one]
    have hlhs : choose (2 * (n / 2) + 1) (2 * (k / 2) + 1) =
        choose (2 * (n / 2)) (2 * (k / 2)) + choose (2 * (n / 2)) (2 * (k / 2) + 1) := rfl
    have he := hev (k / 2)
    have ho := hodd (k / 2)
    rw [← hn_div, ← hk_div] at hlhs
    rw [← hk_div] at ho
    rw [hlhs]
    omega

/-- `choose n k` is odd iff every 1-bit of `k` is a 1-bit of `n`. -/
theorem choose_odd_iff_testBit (n k : Nat) :
    choose n k % 2 = 1 ↔ ∀ b, k.testBit b = true → n.testBit b = true := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      cases k with
      | zero => simp [choose]
      | succ k' =>
        constructor
        · intro h; simp [choose] at h
        · intro h
          have heq : k' + 1 = 0 := Nat.eq_of_testBit_eq fun b => by
            cases hb : (k' + 1).testBit b with
            | false => simp
            | true =>
              have := h b hb
              simp at this
          omega
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      rw [lucas_mod_two]
      have h_ih := ih (n / 2) hlt (k / 2)
      constructor
      · intro h b hb
        have hmod : choose (n / 2) (k / 2) % 2 = 1 ∧ choose (n % 2) (k % 2) = 1 := by
          rcases Nat.mod_two_eq_zero_or_one n with hn' | hn' <;>
          rcases Nat.mod_two_eq_zero_or_one k with hk' | hk' <;>
          rw [hn', hk'] at h ⊢ <;>
          simp [choose] at h ⊢ <;>
          exact h
        cases b with
        | zero =>
          simp only [Nat.testBit_zero] at hb ⊢
          rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
          · rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
            · simp [hk0] at hb
            · rw [hn0, hk1] at hmod; simp [choose] at hmod
          · simp [hn1]
        | succ b' =>
          rw [Nat.testBit_succ] at hb ⊢
          exact h_ih.mp hmod.1 b' hb
      · intro h
        have h1 : choose (n / 2) (k / 2) % 2 = 1 := by
          apply h_ih.mpr
          intro b' hb'
          have := h (b' + 1) (by rw [Nat.testBit_succ]; exact hb')
          rwa [Nat.testBit_succ] at this
        have h2 : choose (n % 2) (k % 2) = 1 := by
          rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
          · rw [hk0, choose_zero_right]
          · have h0 := h 0 (by simp [Nat.testBit_zero, hk1])
            simp only [Nat.testBit_zero] at h0
            rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
            · simp [hn0] at h0
            · rw [hn1, hk1]; rfl
        rw [h2, Nat.mul_one]
        exact h1

/-- `choose n k` is odd iff `(k &&& n) = k`. -/
theorem choose_odd_iff_and (n k : Nat) :
    choose n k % 2 = 1 ↔ (k &&& n) = k := by
  rw [choose_odd_iff_testBit]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and]
    cases hk : k.testBit b with
    | false => simp
    | true => simp [h b hk]
  · intro h b hb
    have := congrArg (fun x => x.testBit b) h
    rw [Nat.testBit_and, hb, Bool.true_and] at this
    exact this

/-!
## 2. Bitwise Lemmas and Disjointness Characterization

Goal of this section:
  Rephrase Lucas's condition in a form that makes triangle sides trivial to analyze:
    `C(n, k)` is odd  <=>  `k <= n ∧ (k &&& (n - k)) = 0`
  (i.e. `k` and `n - k` have no overlapping 1-bits, so adding them produces no carries).

Why this form is so useful:
  Along the three sides of a triangle with top `(i, j)` and `m = i - j`:
  - Right hypotenuse `(i + t, j + t)`: `(i + t) - (j + t) = m` is constant!
    So oddness becomes `(j + t) &&& m = 0`.
  - Left vertical leg `(i + t, j)`: `j` is constant!
    So oddness becomes `j &&& (m + t) = 0`.
  - Horizontal base `(i + d, j + t)`: oddness becomes `(j + t) &&& (m + d - t) = 0`.

We also prove small bit-manipulation facts needed in Section 3:
  - Adding/subtracting `2^b` flips bit `b` (`testBit_add_two_pow`, `testBit_sub_two_pow`).
  - `2^k ∣ x` iff the lowest `k` bits of `x` are all 0 (`dvd_two_pow_iff_testBit`).
  - For any `t < 2^k`, `t` and `(2^k - 1) - t` are bitwise disjoint (`and_complement_eq_zero`).
-/

/-- If `a &&& b = 0`, addition has no carries: `(a + b).testBit r = (a.testBit r || b.testBit r)`. -/
theorem testBit_add_of_and_eq_zero {a b : Nat} (h : a &&& b = 0) (r : Nat) :
    (a + b).testBit r = (a.testBit r || b.testBit r) := by
  induction r generalizing a b with
  | zero =>
    have h0 := congrArg (fun x => x.testBit 0) h
    simp only [Nat.testBit_zero] at h0 ⊢
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb] at h0 ⊢
    all_goals omega
  | succ r ih =>
    have h0 := congrArg (fun x => x.testBit 0) h
    simp only [Nat.testBit_zero] at h0
    have hdiv_add : (a + b) / 2 = a / 2 + b / 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp [ha, hb] at h0 <;> omega
    have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      have hk := congrArg (fun x => x.testBit (k + 1)) h
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hk
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hk
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv_add]
    exact ih hdiv_and

/-- If every 1-bit of `k` is a 1-bit of `n`, then `k ≤ n` and `k &&& (n - k) = 0`. -/
theorem and_sub_eq_zero_of_testBit_imp {n k : Nat}
    (h : ∀ b, k.testBit b = true → n.testBit b = true) :
    k ≤ n ∧ (k &&& (n - k)) = 0 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      have hk0 : k = 0 := Nat.eq_of_testBit_eq fun b => by
        cases hb : k.testBit b with
        | false => simp
        | true => have := h b hb; simp at this
      subst hk0
      simp
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      have hsub : ∀ b, (k / 2).testBit b = true → (n / 2).testBit b = true := by
        intro b hb
        have := h (b + 1) (by rw [Nat.testBit_succ]; exact hb)
        rwa [Nat.testBit_succ] at this
      rcases ih (n / 2) hlt hsub with ⟨hle, hand⟩
      have hmod : k % 2 ≤ n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · omega
        · have := h 0 (by simp [Nat.testBit_zero, hk1])
          simp only [Nat.testBit_zero] at this
          rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
          · simp [hn0] at this
          · omega
      refine ⟨by omega, ?_⟩
      apply Nat.eq_of_testBit_eq
      intro b
      cases b with
      | zero =>
        simp only [Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one k with hk' | hk' <;>
        rcases Nat.mod_two_eq_zero_or_one n with hn' | hn' <;>
        simp [hk', hn'] at hmod ⊢
        omega
      | succ b' =>
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv_sub : (n - k) / 2 = n / 2 - k / 2 := by omega
        rw [hdiv_sub]
        have := congrArg (fun x => x.testBit b') hand
        simpa [Nat.testBit_and] using this

/-- `choose n k` is odd iff `k ≤ n` and `k &&& (n - k) = 0`. -/
theorem choose_odd_iff_disjoint (n k : Nat) :
    choose n k % 2 = 1 ↔ k ≤ n ∧ (k &&& (n - k)) = 0 := by
  rw [choose_odd_iff_testBit]
  constructor
  · exact and_sub_eq_zero_of_testBit_imp
  · rintro ⟨hle, hand⟩ b hb
    have heq : k + (n - k) = n := Nat.add_sub_of_le hle
    rw [← heq, testBit_add_of_and_eq_zero hand b, hb]
    rfl

/-- Adding `2^b` flips bit `b`. -/
theorem testBit_add_two_pow (x b : Nat) :
    (x + 2 ^ b).testBit b = !(x.testBit b) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hdiv : (x + 2 ^ b) / 2 ^ b = x / 2 ^ b + 1 := Nat.add_div_right x hpos
  rw [hdiv]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ b) with h | h <;>
  simp [h]
  all_goals omega

/-- Subtracting `2^b` (when `2^b ≤ x`) flips bit `b`. -/
theorem testBit_sub_two_pow {x b : Nat} (hle : 2 ^ b ≤ x) :
    (x - 2 ^ b).testBit b = !(x.testBit b) := by
  have h := testBit_add_two_pow (x - 2 ^ b) b
  rw [Nat.sub_add_cancel hle] at h
  cases hx : (x - 2 ^ b).testBit b <;> simp [hx] at h ⊢ <;> exact h

/-- Divisibility by `2^k` iff all bits `< k` are `false`. -/
theorem dvd_two_pow_iff_testBit (x k : Nat) :
    2 ^ k ∣ x ↔ ∀ r < k, x.testBit r = false := by
  constructor
  · rintro ⟨q, rfl⟩ r hr
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hsplit : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hr)]
    have h1 : 2 ^ k * q / 2 ^ r = 2 ^ (k - r) * q := by
      rw [hsplit, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
    rw [h1]
    have hpow : 2 ^ (k - r) = 2 * 2 ^ (k - r - 1) := by
      have : 2 ^ ((k - r - 1) + 1) = 2 * 2 ^ (k - r - 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hkr : (k - r - 1) + 1 = k - r := by omega
      rwa [hkr] at this
    rw [hpow, Nat.mul_assoc]
    simp
  · intro h
    suffices hmod : x % 2 ^ k = 0 from Nat.dvd_of_mod_eq_zero hmod
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hr : r < k
    · simp [hr, h r hr]
    · simp [hr]

/-- If `2^k ∣ a` and `b < 2^k`, then `a &&& b = 0`. -/
theorem and_eq_zero_of_dvd_of_lt {a b k : Nat} (hdvd : 2 ^ k ∣ a) (hlt : b < 2 ^ k) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hr : r < k
  · rw [(dvd_two_pow_iff_testBit a k).mp hdvd r hr, Bool.false_and]
  · have hge : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    have hbr : b.testBit r = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hge)
    rw [hbr, Bool.and_false]

/-- For `t < 2^k`, `t &&& (2^k - 1 - t) = 0`. -/
theorem and_complement_eq_zero {k t : Nat} (ht : t < 2 ^ k) :
    t &&& (2 ^ k - 1 - t) = 0 := by
  have h1 : ∀ b, t.testBit b = true → (2 ^ k - 1).testBit b = true := by
    intro b hb
    have hbk : b < k := by
      by_cases hlt : b < k
      · exact hlt
      · have : 2 ^ k ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
        have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht this)
        rw [this] at hb; cases hb
    rw [Nat.testBit_two_pow_sub_one]
    simp [hbk]
  exact (and_sub_eq_zero_of_testBit_imp h1).2

/-!
## 3. Combinatorial Definition of A262260 and Characterization

Goal of this section:
  1. Formalize the exact geometric notion of a valid triangle in Pascal's triangle
     modulo 2 (`isTriangle i j d`), matching the OEIS diagram and the C++ program
     in the 2012 paper.
  2. Define the 2-adic valuation `v2 x` (so `v2 (n + 1)` equals the number of
     trailing 1-bits in the binary expansion of `n`).
  3. Prove `isTriangle_iff`: the triangles whose base lies on row `n` are in exact
     correspondence with pairs `(k, j)` where:
       - `1 <= k <= v2 (n + 1)` (the side length MUST be `d = 2^k - 1`), and
       - `(j &&& (n - d)) = j` (`j` is a bitwise submask of the top row `i = n - d`).

Key intuition for the forward direction of `isTriangle_iff`:
  Let `m = i - j` and let `k = log2(d) + 1` so `2^(k-1) <= d < 2^k`.
  - For any bit `r < k`, we have `2^r <= d`. Because `(j + t) &&& m = 0` holds for
    both `t = 0` and `t = 2^r` (and adding `2^r` flips bit `r` of `j`), bit `r` of `m`
    must be 0. Symmetrically, bit `r` of `j` must be 0. Thus `2^k ∣ j` and `2^k ∣ m`.
  - Since the bottom `k` bits of `j` and `m` are 0, the base condition
    `(j + t) &&& (m + d - t) = 0` forces `t &&& (d - t) = 0` for all `t <= d`.
  - If `d` had any 0-bit at position `r < k`, choosing `t = 2^r <= d` would flip
    bit `r` of `d - 2^r` to 1, giving a 1-bit collision at position `r`!
  - Therefore all `k` lowest bits of `d` are 1, i.e. `d = 2^k - 1`.
-/

/-- A valid triangle in Pascal's triangle mod 2 with top vertex `(i, j)` and side length `d ≥ 1`.
    Its three sides are:
    - left leg:   `(i + t, j)` for `0 ≤ t ≤ d`
    - base:       `(i + d, j + t)` for `0 ≤ t ≤ d`
    - right leg:  `(i + t, j + t)` for `0 ≤ t ≤ d` -/
def isTriangle (i j d : Nat) : Prop :=
  1 ≤ d ∧ ∀ t ≤ d,
    choose (i + t) j % 2 = 1 ∧
    choose (i + d) (j + t) % 2 = 1 ∧
    choose (i + t) (j + t) % 2 = 1

/-- `isTriangle i j d` is decidable (we only check finitely many `t ≤ d`),
    which lets us count triangles directly and evaluate concrete values in Lean. -/
instance (i j d : Nat) : Decidable (isTriangle i j d) := by
  unfold isTriangle
  infer_instance

/-- 2-adic valuation `v2 x`: exponent of the highest power of 2 dividing `x` (0 if `x = 0`).
    Note that `v2 (n + 1)` is the number of trailing 1-bits in the binary expansion of `n`. -/
def v2 (x : Nat) : Nat :=
  if h : x = 0 then 0
  else if x % 2 = 0 then v2 (x / 2) + 1
  else 0
termination_by x
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

/-- `2^(v2 x)` always divides `x`. -/
theorem two_pow_v2_dvd (x : Nat) : 2 ^ v2 x ∣ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    unfold v2
    split
    · subst_vars; simp
    · rename_i hne
      split
      · rename_i hev
        have hlt : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by omega)
        rcases ih (x / 2) hlt with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [Nat.pow_succ, Nat.mul_right_comm]
        omega
      · simp

/-- `v2 x` is maximal: for `x ≠ 0`, `2^(v2 x + 1)` does NOT divide `x`. -/
theorem not_two_pow_v2_succ_dvd {x : Nat} (hx : x ≠ 0) : ¬ (2 ^ (v2 x + 1) ∣ x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    unfold v2
    rw [dite_eq_right_of_eq_false (eq_false hx)]
    split
    · rename_i hev
      have hlt : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by omega)
      have hne2 : x / 2 ≠ 0 := by omega
      intro ⟨q, hq⟩
      apply ih (x / 2) hlt hne2
      refine ⟨q, ?_⟩
      have hpow : 2 ^ (v2 (x / 2) + 1 + 1) * q = 2 * (2 ^ (v2 (x / 2) + 1) * q) := by
        rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2]
      rw [hpow] at hq
      omega
    · rename_i hodd
      intro ⟨q, hq⟩
      simp only [Nat.zero_add, Nat.pow_one] at hq
      omega

/-- Characterization of `v2`: for `x ≠ 0`, `2^k ∣ x` iff `k ≤ v2 x`. -/
theorem two_pow_dvd_iff_le_v2 {x k : Nat} (hx : x ≠ 0) :
    2 ^ k ∣ x ↔ k ≤ v2 x := by
  constructor
  · intro hdvd
    by_cases hle : k ≤ v2 x
    · exact hle
    · have hge : v2 x + 1 ≤ k := by omega
      have hpow : 2 ^ (v2 x + 1) ∣ 2 ^ k := by
        refine ⟨2 ^ (k - (v2 x + 1)), ?_⟩
        rw [← Nat.pow_add, Nat.add_sub_of_le hge]
      exact False.elim (not_two_pow_v2_succ_dvd hx (Nat.dvd_trans hpow hdvd))
  · intro hle
    have hpow : 2 ^ k ∣ 2 ^ v2 x := by
      refine ⟨2 ^ (v2 x - k), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    exact Nat.dvd_trans hpow (two_pow_v2_dvd x)

/-- Core characterization: a triangle with base on row `n` (so `i = n - d`, `1 ≤ d ≤ n`)
    is valid iff `d = 2^k - 1` for some `1 ≤ k ≤ v2 (n + 1)` and `(j &&& (n - d)) = j`. -/
theorem isTriangle_iff (n d j : Nat) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    isTriangle (n - d) j d ↔
      ∃ k, 1 ≤ k ∧ k ≤ v2 (n + 1) ∧ d = 2 ^ k - 1 ∧ (j &&& (n - d)) = j := by
  let i := n - d
  have hid : i + d = n := Nat.sub_add_cancel hdn
  constructor
  · intro ⟨_, hall⟩
    have h0 := hall 0 (Nat.zero_le d)
    have hji : j ≤ i := ((choose_odd_iff_disjoint i j).mp (by simpa using h0.1)).1
    let m := i - j
    have hjm_sum : j + m = i := Nat.add_sub_of_le hji
    -- Translate the 3 sides into bitwise disjointness conditions
    have hL : ∀ t ≤ d, j &&& (m + t) = 0 := by
      intro t ht
      have h := ((choose_odd_iff_disjoint (i + t) j).mp (hall t ht).1).2
      have : i + t - j = m + t := by omega
      rwa [this] at h
    have hR : ∀ t ≤ d, (j + t) &&& m = 0 := by
      intro t ht
      have h := ((choose_odd_iff_disjoint (i + t) (j + t)).mp (hall t ht).2.2).2
      have : i + t - (j + t) = m := by omega
      rwa [this] at h
    have hB : ∀ t ≤ d, (j + t) &&& (m + (d - t)) = 0 := by
      intro t ht
      have h := ((choose_odd_iff_disjoint (i + d) (j + t)).mp (hall t ht).2.1).2
      have : i + d - (j + t) = m + (d - t) := by omega
      rwa [this] at h
    -- Let k = Nat.log2 d + 1, so 2^(k-1) ≤ d < 2^k
    let k := Nat.log2 d + 1
    have hk1 : 1 ≤ k := by omega
    have hd_lt : d < 2 ^ k := Nat.lt_log2_self
    have hd_ge : 2 ^ (k - 1) ≤ d := by
      have : k - 1 = Nat.log2 d := by omega
      rw [this]
      exact Nat.log2_self_le (by omega)
    -- For every bit r < k, 2^r ≤ d, so bit r of both j and m must be false
    have hbit_m : ∀ r < k, m.testBit r = false := by
      intro r hr
      have h2r : 2 ^ r ≤ d := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hd_ge
      have h0r := congrArg (fun x => x.testBit r) (hR 0 (Nat.zero_le d))
      have h1r := congrArg (fun x => x.testBit r) (hR (2 ^ r) h2r)
      simp only [Nat.add_zero, Nat.testBit_and, Nat.zero_testBit, testBit_add_two_pow] at h0r h1r
      cases hj : j.testBit r <;> simp [hj] at h0r h1r
      · exact h1r
      · exact h0r
    have hbit_j : ∀ r < k, j.testBit r = false := by
      intro r hr
      have h2r : 2 ^ r ≤ d := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hd_ge
      have h0r := congrArg (fun x => x.testBit r) (hL 0 (Nat.zero_le d))
      have h1r := congrArg (fun x => x.testBit r) (hL (2 ^ r) h2r)
      simp only [Nat.add_zero, Nat.testBit_and, Nat.zero_testBit, testBit_add_two_pow] at h0r h1r
      cases hm : m.testBit r <;> simp [hm] at h0r h1r
      · exact h1r
      · exact h0r
    have hdvd_j : 2 ^ k ∣ j := (dvd_two_pow_iff_testBit j k).mpr hbit_j
    have hdvd_m : 2 ^ k ∣ m := (dvd_two_pow_iff_testBit m k).mpr hbit_m
    -- Show every bit r < k of d is true, so d = 2^k - 1
    have hbit_d : ∀ r < k, d.testBit r = true := by
      intro r hr
      cases hd_r : d.testBit r with
      | true => rfl
      | false =>
        have h2r : 2 ^ r ≤ d := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hd_ge
        have hBt := congrArg (fun x => x.testBit r) (hB (2 ^ r) h2r)
        have hand_jt : j &&& 2 ^ r = 0 :=
          and_eq_zero_of_dvd_of_lt hdvd_j (Nat.pow_lt_pow_right (by omega) hr)
        have hand_mdt : m &&& (d - 2 ^ r) = 0 :=
          and_eq_zero_of_dvd_of_lt hdvd_m (Nat.lt_of_le_of_lt (Nat.sub_le d (2 ^ r)) hd_lt)
        rw [Nat.testBit_and, testBit_add_of_and_eq_zero hand_jt r,
            testBit_add_of_and_eq_zero hand_mdt r,
            hbit_j r hr, hbit_m r hr, Bool.false_or, Bool.false_or,
            Nat.testBit_two_pow_self, testBit_sub_two_pow h2r, hd_r] at hBt
        simp at hBt
    have hd_eq : d = 2 ^ k - 1 := by
      apply Nat.eq_of_testBit_eq
      intro r
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hr : r < k
      · simp [hr, hbit_d r hr]
      · have hge : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        have hfr : d.testBit r = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd_lt hge)
        simp [hr, hfr]
    -- Show k ≤ v2 (n + 1)
    have hdvd_n1 : 2 ^ k ∣ n + 1 := by
      rcases hdvd_j with ⟨qj, hqj⟩
      rcases hdvd_m with ⟨qm, hqm⟩
      refine ⟨qj + qm + 1, ?_⟩
      have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have hk_le : k ≤ v2 (n + 1) := (two_pow_dvd_iff_le_v2 (Nat.succ_ne_zero n)).mp hdvd_n1
    -- Show (j &&& i) = j
    have hand_ji : (j &&& i) = j := (choose_odd_iff_and i j).mp (by simpa using h0.1)
    exact ⟨k, hk1, hk_le, hd_eq, hand_ji⟩
  · rintro ⟨k, hk1, hk_le, hd_eq, hand_ji⟩
    refine ⟨hd1, ?_⟩
    have hdvd_n1 : 2 ^ k ∣ n + 1 := (two_pow_dvd_iff_le_v2 (Nat.succ_ne_zero n)).mpr hk_le
    have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hdvd_i : 2 ^ k ∣ i := by
      rcases hdvd_n1 with ⟨q, hq⟩
      refine ⟨q - 1, ?_⟩
      have hq1 : 1 ≤ q := by
        cases q with
        | zero => simp at hq
        | succ q' => omega
      have : 2 ^ k * (q - 1) = 2 ^ k * q - 2 ^ k := Nat.mul_sub_one (2 ^ k) q
      omega
    have hchoose_ij : choose i j % 2 = 1 := (choose_odd_iff_and i j).mpr hand_ji
    rcases (choose_odd_iff_disjoint i j).mp hchoose_ij with ⟨hji, hjm_and⟩
    let m := i - j
    have hjm_sum : j + m = i := Nat.add_sub_of_le hji
    have hdvd_j : 2 ^ k ∣ j := by
      rw [dvd_two_pow_iff_testBit]
      intro r hr
      have hir := (dvd_two_pow_iff_testBit i k).mp hdvd_i r hr
      have := congrArg (fun x => x.testBit r) hand_ji
      rw [Nat.testBit_and, hir, Bool.and_false] at this
      exact this.symm
    have hdvd_m : 2 ^ k ∣ m := by
      rcases hdvd_i with ⟨qi, hqi⟩
      rcases hdvd_j with ⟨qj, hqj⟩
      refine ⟨qi - qj, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    intro t ht
    have ht_lt : t < 2 ^ k := by omega
    have hdt_lt : d - t < 2 ^ k := by omega
    have hand_jt : j &&& t = 0 := and_eq_zero_of_dvd_of_lt hdvd_j ht_lt
    have hand_mt : m &&& t = 0 := and_eq_zero_of_dvd_of_lt hdvd_m ht_lt
    have hand_mdt : m &&& (d - t) = 0 := and_eq_zero_of_dvd_of_lt hdvd_m hdt_lt
    have hand_tdt : t &&& (d - t) = 0 := by
      rw [hd_eq]; exact and_complement_eq_zero ht_lt
    refine ⟨?_, ?_, ?_⟩
    · -- Left leg: choose (i + t) j % 2 = 1
      rw [choose_odd_iff_disjoint]
      refine ⟨by omega, ?_⟩
      have heq : i + t - j = m + t := by omega
      rw [heq]
      apply Nat.eq_of_testBit_eq
      intro r
      rw [Nat.testBit_and, testBit_add_of_and_eq_zero hand_mt r, Nat.zero_testBit]
      have h1 := congrArg (fun x => x.testBit r) hjm_and
      have h2 := congrArg (fun x => x.testBit r) hand_jt
      simp only [Nat.testBit_and, Nat.zero_testBit] at h1 h2
      cases hj : j.testBit r <;> simp [hj] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    · -- Base: choose (i + d) (j + t) % 2 = 1
      rw [choose_odd_iff_disjoint]
      refine ⟨by omega, ?_⟩
      have heq : i + d - (j + t) = m + (d - t) := by omega
      rw [heq]
      apply Nat.eq_of_testBit_eq
      intro r
      rw [Nat.testBit_and, testBit_add_of_and_eq_zero hand_jt r,
          testBit_add_of_and_eq_zero hand_mdt r, Nat.zero_testBit]
      have h1 := congrArg (fun x => x.testBit r) hjm_and
      have h2 := congrArg (fun x => x.testBit r) hand_mt
      have h3 := congrArg (fun x => x.testBit r) (and_eq_zero_of_dvd_of_lt hdvd_j hdt_lt)
      have h4 := congrArg (fun x => x.testBit r) hand_tdt
      simp only [Nat.testBit_and, Nat.zero_testBit] at h1 h2 h3 h4
      cases hj : j.testBit r <;> cases ht' : t.testBit r <;> simp [hj, ht'] at h1 h2 h3 h4 ⊢
      · exact ⟨h2, h4⟩
      · exact ⟨h1, h3⟩
      · exact ⟨h1, h3⟩
    · -- Right leg: choose (i + t) (j + t) % 2 = 1
      rw [choose_odd_iff_disjoint]
      refine ⟨by omega, ?_⟩
      have heq : i + t - (j + t) = m := by omega
      rw [heq]
      apply Nat.eq_of_testBit_eq
      intro r
      rw [Nat.testBit_and, testBit_add_of_and_eq_zero hand_jt r, Nat.zero_testBit]
      have h1 := congrArg (fun x => x.testBit r) hjm_and
      have h2 := congrArg (fun x => x.testBit r) hand_mt
      simp only [Nat.testBit_and, Nat.zero_testBit] at h1 h2
      cases hm' : m.testBit r <;> simp [hm'] at h1 h2 ⊢
      exact ⟨by cases hj : j.testBit r <;> simp_all [m], h2⟩

/-!
## 4. Finite Counting, Popcount, and OEIS Sequences

Goal of this section:
  Turn the structural theorem `isTriangle_iff` into an exact count `deltaComb_eq`:
    `deltaComb n = A001316 n - A001316 (n + 1) / 2`.

How the counting works:
  1. `deltaComb n` sums, over all candidate side lengths `d = 1..n`, the number
     of valid starting columns `j` on row `i = n - d`.
  2. `aComb n` is the cumulative sum `deltaComb 0 + ... + deltaComb n` = A262260(n).
  3. By `isTriangle_iff`, only `d = 2^k - 1` (for `1 <= k <= v = v2(n + 1)`)
     contribute nonzero terms.
  4. For each such `k`, the valid columns `j` are precisely the bitwise submasks of
     `n - (2^k - 1)`, and there are `2^(popcount (n - (2^k - 1))) = 2^(popcount n - k)`
     of them (`countRange_submasks` + `popcount_sub_two_pow_sub_one`).
  5. Summing the geometric series over `k = 1..v` yields:
       `2^(popcount n) - 2^(popcount n - v)`.
  6. Since `popcount (n + 1) = popcount n - v + 1` (`popcount_succ`), the second
     term is precisely `2^(popcount (n + 1)) / 2 = A001316(n + 1) / 2`!
-/

/-- Finite sum `f 0 + f 1 + ... + f (bound - 1)`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumRange m f + f m

/-- Count of natural numbers `x < bound` satisfying the boolean predicate `p x`. -/
def countRange (bound : Nat) (p : Nat → Bool) : Nat :=
  sumRange bound (fun x => if p x then 1 else 0)

/-- If two functions agree on `0..bound-1`, their `sumRange` values are equal. -/
theorem sumRange_congr {bound : Nat} {f g : Nat → Nat} (h : ∀ x < bound, f x = g x) :
    sumRange bound f = sumRange bound g := by
  induction bound with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun x hx => h x (by omega)), h m (by omega)]

/-- Summing the constant 0 function gives 0. -/
theorem sumRange_zero (bound : Nat) : sumRange bound (fun _ => 0) = 0 := by
  induction bound with
  | zero => rfl
  | succ m ih => simp [sumRange, ih]

/-- Linearity of `sumRange` with respect to addition. -/
theorem sumRange_add (bound : Nat) (f g : Nat → Nat) :
    sumRange bound (fun x => f x + g x) = sumRange bound f + sumRange bound g := by
  induction bound with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih]; omega

/-- Pulling a constant factor out of `sumRange`. -/
theorem sumRange_mul_left (bound c : Nat) (f : Nat → Nat) :
    sumRange bound (fun x => c * f x) = c * sumRange bound f := by
  induction bound with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih, Nat.mul_add]

/-- Splitting a sum over `0..2m-1` into its even indices `2j` and odd indices `2j+1`. -/
theorem sumRange_two_mul (m : Nat) (f : Nat → Nat) :
    sumRange (2 * m) f = sumRange m (fun j => f (2 * j)) + sumRange m (fun j => f (2 * j + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h]
    simp only [sumRange, ih]
    omega

/-- Number of triangles with base on row `n` (0-indexed). -/
def deltaComb (n : Nat) : Nat :=
  sumRange n (fun d0 =>
    countRange (n - (d0 + 1) + 1) (fun j =>
      decide (isTriangle (n - (d0 + 1)) j (d0 + 1))))

/-- A262260(n): total number of triangles in rows `0..n` of Pascal's triangle mod 2. -/
def aComb (n : Nat) : Nat :=
  sumRange (n + 1) deltaComb

/-- Binary weight (number of 1-bits in the binary representation of `x`, OEIS A000120). -/
def popcount (x : Nat) : Nat :=
  if h : x = 0 then 0
  else popcount (x / 2) + x % 2
termination_by x
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

theorem popcount_zero : popcount 0 = 0 := by
  rw [popcount]; simp

theorem popcount_two_mul (q : Nat) : popcount (2 * q) = popcount q := by
  by_cases hq : q = 0
  · subst hq; simp [popcount_zero]
  · have hunfold : popcount (2 * q) =
        if h : 2 * q = 0 then 0 else popcount (2 * q / 2) + 2 * q % 2 := by
      rw [popcount]
    rw [hunfold]
    have hne : 2 * q ≠ 0 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hne)]
    have hdiv : 2 * q / 2 = q := by omega
    have hmod : 2 * q % 2 = 0 := by omega
    rw [hdiv, hmod, Nat.add_zero]

theorem popcount_two_mul_add_one (q : Nat) : popcount (2 * q + 1) = popcount q + 1 := by
  have hunfold : popcount (2 * q + 1) =
      if h : 2 * q + 1 = 0 then 0 else popcount ((2 * q + 1) / 2) + (2 * q + 1) % 2 := by
    rw [popcount]
  rw [hunfold]
  have hne : 2 * q + 1 ≠ 0 := by omega
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  have hdiv : (2 * q + 1) / 2 = q := by omega
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  rw [hdiv, hmod]

theorem popcount_one : popcount 1 = 1 := by
  have := popcount_two_mul_add_one 0
  simpa [popcount_zero] using this

/-- OEIS A001316 (Gould's sequence): number of odd entries in row `n` of Pascal's triangle. -/
def A001316 (n : Nat) : Nat := 2 ^ popcount n

/-- OEIS A006046: total number of odd entries in the first `n` rows `0..n-1`. -/
def A006046 (n : Nat) : Nat := sumRange n A001316

/-- OEIS A088512: `0` for `n = 0`, and `2^(popcount n - 1) - 1` for `n ≥ 1`. -/
def A088512 (n : Nat) : Nat :=
  if n = 0 then 0 else 2 ^ (popcount n - 1) - 1

/-- Highest power of 2 less than or equal to `x` (for `x ≥ 1`; `0` for `x = 0`). -/
def highestPow2Le (x : Nat) : Nat :=
  if x = 0 then 0 else 2 ^ Nat.log2 x

/-- Number of bitwise submasks `j ≤ x` of `x` is `2 ^ popcount x`. -/
theorem countRange_submasks (x : Nat) :
    countRange (x + 1) (fun j => decide ((j &&& x) = j)) = 2 ^ popcount x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx
      simp [countRange, sumRange, popcount_zero]
    · have hlt : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by omega)
      have h_ih := ih (x / 2) hlt
      have heven_and : ∀ j q, ((2 * j) &&& (2 * q) = 2 * j) ↔ (j &&& q = j) := by
        intro j q
        constructor
        · intro h
          apply Nat.eq_of_testBit_eq
          intro b
          have := congrArg (fun z => z.testBit (b + 1)) h
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at this
          have hd1 : (2 * j) / 2 = j := by omega
          have hd2 : (2 * q) / 2 = q := by omega
          rw [hd1, hd2] at this
          rw [Nat.testBit_and]
          exact this
        · intro h
          apply Nat.eq_of_testBit_eq
          intro b
          cases b with
          | zero => simp [Nat.testBit_zero]
          | succ b' =>
            have := congrArg (fun z => z.testBit b') h
            rw [Nat.testBit_and] at this
            rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
            have hd1 : (2 * j) / 2 = j := by omega
            have hd2 : (2 * q) / 2 = q := by omega
            rw [hd1, hd2]
            exact this
      have heven_odd_and : ∀ j q, ((2 * j) &&& (2 * q + 1) = 2 * j) ↔ (j &&& q = j) := by
        intro j q
        constructor
        · intro h
          apply Nat.eq_of_testBit_eq
          intro b
          have := congrArg (fun z => z.testBit (b + 1)) h
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at this
          have hd1 : (2 * j) / 2 = j := by omega
          have hd2 : (2 * q + 1) / 2 = q := by omega
          rw [hd1, hd2] at this
          rw [Nat.testBit_and]
          exact this
        · intro h
          apply Nat.eq_of_testBit_eq
          intro b
          cases b with
          | zero => simp [Nat.testBit_zero]
          | succ b' =>
            have := congrArg (fun z => z.testBit b') h
            rw [Nat.testBit_and] at this
            rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
            have hd1 : (2 * j) / 2 = j := by omega
            have hd2 : (2 * q + 1) / 2 = q := by omega
            rw [hd1, hd2]
            exact this
      have hodd_odd_and : ∀ j q, ((2 * j + 1) &&& (2 * q + 1) = 2 * j + 1) ↔ (j &&& q = j) := by
        intro j q
        constructor
        · intro h
          apply Nat.eq_of_testBit_eq
          intro b
          have := congrArg (fun z => z.testBit (b + 1)) h
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at this
          have hd1 : (2 * j + 1) / 2 = j := by omega
          have hd2 : (2 * q + 1) / 2 = q := by omega
          rw [hd1, hd2] at this
          rw [Nat.testBit_and]
          exact this
        · intro h
          apply Nat.eq_of_testBit_eq
          intro b
          cases b with
          | zero => simp [Nat.testBit_zero]
          | succ b' =>
            have := congrArg (fun z => z.testBit b') h
            rw [Nat.testBit_and] at this
            rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
            have hd1 : (2 * j + 1) / 2 = j := by omega
            have hd2 : (2 * q + 1) / 2 = q := by omega
            rw [hd1, hd2]
            exact this
      have hodd_even_false : ∀ j q, ¬ ((2 * j + 1) &&& (2 * q) = 2 * j + 1) := by
        intro j q h
        have := congrArg (fun z => z.testBit 0) h
        simp [Nat.testBit_zero] at this
      rcases Nat.mod_two_eq_zero_or_one x with hmod | hmod
      · have hx_eq : x = 2 * (x / 2) := by omega
        rw [hx_eq, popcount_two_mul]
        unfold countRange
        simp only [sumRange]
        rw [sumRange_two_mul]
        have h1 : sumRange (x / 2) (fun j => if decide (2 * j &&& 2 * (x / 2) = 2 * j) then 1 else 0) =
            sumRange (x / 2) (fun j => if decide (j &&& (x / 2) = j) then 1 else 0) := by
          apply sumRange_congr; intro j _; simp [heven_and]
        have h2 : sumRange (x / 2) (fun j => if decide (2 * j + 1 &&& 2 * (x / 2) = 2 * j + 1) then 1 else 0) = 0 :=
          Eq.trans (sumRange_congr fun j _ => by simp [hodd_even_false]) (sumRange_zero _)
        have hlast : (if decide (2 * (x / 2) &&& 2 * (x / 2) = 2 * (x / 2)) then 1 else 0) =
            (if decide ((x / 2) &&& (x / 2) = (x / 2)) then 1 else 0) := by
          simp
        rw [h1, h2, Nat.add_zero, hlast]
        exact h_ih
      · have hx_eq : x = 2 * (x / 2) + 1 := by omega
        rw [hx_eq, popcount_two_mul_add_one, Nat.pow_succ]
        unfold countRange
        have h2 : 2 * (x / 2) + 1 + 1 = 2 * (x / 2 + 1) := by omega
        rw [h2, sumRange_two_mul]
        have h1 : sumRange (x / 2 + 1) (fun j => if decide (2 * j &&& (2 * (x / 2) + 1) = 2 * j) then 1 else 0) =
            sumRange (x / 2 + 1) (fun j => if decide (j &&& (x / 2) = j) then 1 else 0) := by
          apply sumRange_congr; intro j _; simp [heven_odd_and]
        have h3 : sumRange (x / 2 + 1) (fun j => if decide (2 * j + 1 &&& (2 * (x / 2) + 1) = 2 * j + 1) then 1 else 0) =
            sumRange (x / 2 + 1) (fun j => if decide (j &&& (x / 2) = j) then 1 else 0) := by
          apply sumRange_congr; intro j _; simp [hodd_odd_and]
        rw [h1, h3]
        unfold countRange at h_ih
        rw [h_ih]
        omega

/-- Subtracting `2^k - 1` when `2^k ∣ (n + 1)` removes exactly `k` trailing 1-bits. -/
theorem popcount_sub_two_pow_sub_one {n k : Nat} (hdvd : 2 ^ k ∣ n + 1) :
    k ≤ popcount n ∧ popcount (n - (2 ^ k - 1)) = popcount n - k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h2 : 2 ∣ n + 1 := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨2 ^ k * q, ?_⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2] at hq
      exact hq
    have hn_odd : n % 2 = 1 := by omega
    have hn_eq : n = 2 * (n / 2) + 1 := by omega
    have hdvd' : 2 ^ k ∣ n / 2 + 1 := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2] at hq
      omega
    rcases ih hdvd' with ⟨hle, hpc⟩
    have hsub : n - (2 ^ (k + 1) - 1) = 2 * (n / 2 - (2 ^ k - 1)) := by
      have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have hle2 : 2 ^ k ≤ n / 2 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd'
      rw [Nat.pow_succ]
      omega
    have hpc_n : popcount n = popcount (n / 2) + 1 := by
      have h := popcount_two_mul_add_one (n / 2)
      rwa [← hn_eq] at h
    rw [hsub, popcount_two_mul, hpc, hpc_n]
    omega

/-- Adding 1 flips `v2 (n + 1)` trailing 1-bits to 0 and one 0-bit to 1. -/
theorem popcount_succ (n : Nat) :
    v2 (n + 1) ≤ popcount n ∧ popcount (n + 1) = popcount n - v2 (n + 1) + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · have hv : v2 (n + 1) = 0 := by
        rw [v2]
        rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero n))]
        have : (n + 1) % 2 ≠ 0 := by omega
        simp [this]
      rw [hv]
      have hn_eq : n = 2 * (n / 2) := by omega
      have hpc1 : popcount (n + 1) = popcount (n / 2) + 1 := by
        have : n + 1 = 2 * (n / 2) + 1 := by omega
        rw [this, popcount_two_mul_add_one]
      have hpc0 : popcount n = popcount (n / 2) := by
        have h := popcount_two_mul (n / 2)
        rwa [← hn_eq] at h
      omega
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      rcases ih (n / 2) hlt with ⟨hle, hpc⟩
      have hv : v2 (n + 1) = v2 (n / 2 + 1) + 1 := by
        have hunfold : v2 (n + 1) =
            if h : n + 1 = 0 then 0 else if (n + 1) % 2 = 0 then v2 ((n + 1) / 2) + 1 else 0 := by
          rw [v2]
        rw [hunfold, dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero n))]
        have hmod : (n + 1) % 2 = 0 := by omega
        have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
        simp [hmod, hdiv]
      have hpc1 : popcount (n + 1) = popcount (n / 2 + 1) := by
        have : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [this, popcount_two_mul]
      have hpc0 : popcount n = popcount (n / 2) + 1 := by
        have h1 : n = 2 * (n / 2) + 1 := by omega
        have h := popcount_two_mul_add_one (n / 2)
        rwa [← h1] at h
      rw [hv, hpc1, hpc, hpc0]
      omega

/-- Geometric sum helper: `∑_{k=0}^{v-1} 2^(s + (v - 1 - k)) = 2^s * (2^v - 1)`. -/
theorem sumRange_pow_two (s v : Nat) :
    sumRange v (fun k => 2 ^ (s + v - (k + 1))) = 2 ^ (s + v) - 2 ^ s := by
  induction v with
  | zero => simp [sumRange]
  | succ v ih =>
    simp only [sumRange]
    have h1 : sumRange v (fun k => 2 ^ (s + (v + 1) - (k + 1))) =
        2 * sumRange v (fun k => 2 ^ (s + v - (k + 1))) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro k hk
      have : s + (v + 1) - (k + 1) = (s + v - (k + 1)) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have h2 : s + (v + 1) - (v + 1) = s := by omega
    rw [h1, ih, h2]
    have hle : 2 ^ s ≤ 2 ^ (s + v) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (s + (v + 1)) = 2 * 2 ^ (s + v) := by
      have : s + (v + 1) = (s + v) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    omega

/-- Helper: summing `f` over `0..bound-1` when `f` is zero outside `{2^(k+1) - 2 | k < v}`
    equals `∑_{k=0}^{v-1} f (2^(k+1) - 2)`. -/
theorem sumRange_supported_on_pow2 (bound v : Nat) (f : Nat → Nat)
    (hbound : ∀ k < v, 2 ^ (k + 1) - 2 < bound)
    (hzero : ∀ x < bound, (∀ k < v, x ≠ 2 ^ (k + 1) - 2) → f x = 0) :
    sumRange bound f = sumRange v (fun k => f (2 ^ (k + 1) - 2)) := by
  induction v generalizing bound with
  | zero =>
    simp only [sumRange]
    rw [← sumRange_zero bound]
    apply sumRange_congr
    intro x hx
    exact hzero x hx (fun k hk => by omega)
  | succ v ih =>
    let p := 2 ^ (v + 1) - 2
    have hp_lt : p < bound := hbound v (by omega)
    -- Split sumRange bound f at p + 1: everything ≥ p + 1 is 0
    have htail : ∀ m, p + 1 ≤ m → m ≤ bound → sumRange m f = sumRange (p + 1) f := by
      intro m hm1 hm2
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases heq : m = p
        · subst heq; rfl
        · have hle : p + 1 ≤ m := by omega
          simp only [sumRange]
          have hfm : f m = 0 := by
            apply hzero m (by omega)
            intro k hk
            have hk_le : 2 ^ (k + 1) ≤ 2 ^ (v + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hih := ihm hle (by omega)
          rw [hih, hfm]
          simp [sumRange]
    rw [htail bound (by omega) (Nat.le_refl bound)]
    simp only [sumRange]
    have h_ih := ih p
      (fun k hk => by
        have hlt : 2 ^ (k + 1) < 2 ^ (v + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        have hpos : 2 ≤ 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        omega)
      (fun x hx hne => by
        apply hzero x (by omega)
        intro k hk
        by_cases hkv : k < v
        · exact hne k hkv
        · have : k = v := by omega
          subst this
          omega)
    rw [h_ih]

/-- Exact formula for `deltaComb n`:
    `deltaComb n = A001316 n - A001316 (n + 1) / 2`. -/
theorem deltaComb_eq (n : Nat) :
    deltaComb n = A001316 n - A001316 (n + 1) / 2 := by
  unfold deltaComb
  let v := v2 (n + 1)
  have hbound : ∀ k < v, 2 ^ (k + 1) - 2 < n := by
    intro k hk
    have hdvd : 2 ^ (k + 1) ∣ n + 1 :=
      (two_pow_dvd_iff_le_v2 (show n + 1 ≠ 0 by omega)).mpr (by omega)
    have hle : 2 ^ (k + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    omega
  have hzero : ∀ d0 < n, (∀ k < v, d0 ≠ 2 ^ (k + 1) - 2) →
      countRange (n - (d0 + 1) + 1) (fun j => decide (isTriangle (n - (d0 + 1)) j (d0 + 1))) = 0 := by
    intro d0 hd0 hne
    unfold countRange
    refine Eq.trans (sumRange_congr fun j _ => ?_) (sumRange_zero _)
    have hnot : ¬ isTriangle (n - (d0 + 1)) j (d0 + 1) := by
      intro htri
      rcases (isTriangle_iff n (d0 + 1) j (by omega) (by omega)).mp htri with ⟨k, hk1, hkv, hdeq, _⟩
      have h2 : 2 ≤ 2 ^ k := by
        have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
        simpa using this
      have hk0 : k - 1 < v := by omega
      have hkeq : (k - 1) + 1 = k := by omega
      apply hne (k - 1) hk0
      rw [hkeq]
      omega
    simp [hnot]
  rw [sumRange_supported_on_pow2 n v _ hbound hzero]
  have hterm : ∀ k < v,
      countRange (n - (2 ^ (k + 1) - 2 + 1) + 1)
        (fun j => decide (isTriangle (n - (2 ^ (k + 1) - 2 + 1)) j (2 ^ (k + 1) - 2 + 1))) =
      2 ^ (popcount n - (k + 1)) := by
    intro k hk
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hd_eq : 2 ^ (k + 1) - 2 + 1 = 2 ^ (k + 1) - 1 := by omega
    rw [hd_eq]
    have hdvd : 2 ^ (k + 1) ∣ n + 1 :=
      (two_pow_dvd_iff_le_v2 (show n + 1 ≠ 0 by omega)).mpr (by omega)
    have hle : 2 ^ (k + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
    have hcount_eq :
        countRange (n - (2 ^ (k + 1) - 1) + 1)
          (fun j => decide (isTriangle (n - (2 ^ (k + 1) - 1)) j (2 ^ (k + 1) - 1))) =
        countRange (n - (2 ^ (k + 1) - 1) + 1)
          (fun j => decide ((j &&& (n - (2 ^ (k + 1) - 1))) = j)) := by
      unfold countRange
      apply sumRange_congr
      intro j _
      have hiff : isTriangle (n - (2 ^ (k + 1) - 1)) j (2 ^ (k + 1) - 1) ↔
          (j &&& (n - (2 ^ (k + 1) - 1))) = j := by
        rw [isTriangle_iff n (2 ^ (k + 1) - 1) j (by omega) (by omega)]
        constructor
        · rintro ⟨_, _, _, _, hand⟩; exact hand
        · intro hand; exact ⟨k + 1, by omega, by omega, rfl, hand⟩
      by_cases h : (j &&& (n - (2 ^ (k + 1) - 1))) = j
      · simp [h, hiff.mpr h]
      · have h' : ¬ isTriangle (n - (2 ^ (k + 1) - 1)) j (2 ^ (k + 1) - 1) := fun ht => h (hiff.mp ht)
        simp [h, h']
    rw [hcount_eq, countRange_submasks, (popcount_sub_two_pow_sub_one hdvd).2]
  rw [sumRange_congr hterm]
  rcases popcount_succ n with ⟨hv_le, hpc_succ⟩
  have hsum_eq : sumRange v (fun k => 2 ^ (popcount n - (k + 1))) =
      sumRange v (fun k => 2 ^ ((popcount n - v) + v - (k + 1))) := by
    apply sumRange_congr
    intro k _
    have : (popcount n - v) + v = popcount n := Nat.sub_add_cancel hv_le
    rw [this]
  rw [hsum_eq, sumRange_pow_two (popcount n - v) v]
  have hadd : (popcount n - v) + v = popcount n := Nat.sub_add_cancel hv_le
  rw [hadd]
  unfold A001316
  rw [hpc_succ, Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2)]

/-!
## 5. Main Theorems: All Three OEIS A262260 Formulas

Now that `deltaComb_eq` gives the exact number of new triangles on every row `n`,
all three OEIS formulas follow cleanly:

1. `aComb_recurrence_simplified`:
     `a(n) = a(n - 1) + A001316(n) - A001316(n + 1) / 2`  (for `n ≥ 1`)
2. `aComb_closed_form`:
     `a(n) = (A006046(n + 1) - A001316(n + 1) + 1) / 2`   (for `n ≥ 0`)
   proved by telescoping `2 * a(n) + A001316(n + 1) = A006046(n + 1) + 1`.
3. `aComb_oeis_recurrence`:
     `a(n) = a(n - 1) + A + B + C - D`                     (for `n > 1`)
   together with `coeffD_eq_A088512` showing that `D = A088512(n + 1)` for all
   `n ≡ 7 (mod 8)`.
   Why `A + B + C - D` works for all `n`:
     - `n` even: all four terms vanish, and `A001316(n) - A001316(n+1)/2 = 0`.
     - `n ≡ 1 (mod 4)`: `v2(n+1) = 1`, `A = 2^(wt(n)-1)` matches `2^wt(n) - 2^(wt(n)-1)`.
     - `n ≡ 3 (mod 8)`: `v2(n+1) = 2`, `A + B = 3 * 2^(wt(n)-2)` matches `2^wt(n) - 2^(wt(n)-2)`.
     - `n ≡ 7 (mod 8)`: `v2(n+1) ≥ 3`, `A + B + C = 2^wt(n) - 1`, and subtracting
       `D = 2^(wt(n+1) - 1) - 1 = A001316(n+1)/2 - 1` cancels the `-1` and leaves
       `2^wt(n) - A001316(n+1)/2`!
-/

/-- **Formula 1 (Simplified recurrence)**:
    For all `n ≥ 1`, `aComb n = aComb (n - 1) + A001316 n - A001316 (n + 1) / 2`. -/
theorem aComb_recurrence_simplified {n : Nat} (hn : 1 ≤ n) :
    aComb n = aComb (n - 1) + A001316 n - A001316 (n + 1) / 2 := by
  have hsplit : aComb n = aComb (n - 1) + deltaComb n := by
    unfold aComb
    have : n + 1 = (n - 1 + 1) + 1 := by omega
    rw [this]
    simp only [sumRange]
    have : n - 1 + 1 = n := by omega
    rw [this]
  rw [hsplit, deltaComb_eq]
  have hle : A001316 (n + 1) / 2 ≤ A001316 n := by
    unfold A001316
    rcases popcount_succ n with ⟨hv_le, hpc_succ⟩
    rw [hpc_succ, Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2)]
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  omega

theorem A001316_zero : A001316 0 = 1 := by
  unfold A001316; rw [popcount_zero]

theorem A001316_one : A001316 1 = 2 := by
  unfold A001316; rw [popcount_one]

theorem A006046_one : A006046 1 = 1 := by
  change sumRange 0 A001316 + A001316 0 = 1
  simp [sumRange, A001316_zero]

/-- Helper identity: `2 * aComb n + A001316 (n + 1) = A006046 (n + 1) + 1`. -/
theorem two_mul_aComb_add_A001316 (n : Nat) :
    2 * aComb n + A001316 (n + 1) = A006046 (n + 1) + 1 := by
  induction n with
  | zero =>
    change 2 * aComb 0 + A001316 1 = A006046 1 + 1
    have h0 : aComb 0 = 0 := by decide
    rw [h0, A001316_one, A006046_one]
  | succ n ih =>
    have hrec := aComb_recurrence_simplified (n := n + 1) (by omega)
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub] at hrec
    have heven : 2 * (A001316 (n + 1 + 1) / 2) = A001316 (n + 1 + 1) := by
      unfold A001316
      rcases popcount_succ (n + 1) with ⟨_, hpc⟩
      rw [hpc, Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2), Nat.mul_comm]
    have hle : A001316 (n + 1 + 1) / 2 ≤ A001316 (n + 1) := by
      unfold A001316
      rcases popcount_succ (n + 1) with ⟨_, hpc⟩
      rw [hpc, Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2)]
      exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    have hsum : A006046 (n + 1 + 1) = A006046 (n + 1) + A001316 (n + 1) := rfl
    omega

/-- **Formula 2 (Closed form via A006046)**:
    For all `n ≥ 0`, `aComb n = (A006046 (n + 1) - A001316 (n + 1) + 1) / 2`. -/
theorem aComb_closed_form (n : Nat) :
    aComb n = (A006046 (n + 1) - A001316 (n + 1) + 1) / 2 := by
  have h := two_mul_aComb_add_A001316 n
  by_cases hn : n = 0
  · subst hn
    have h0 : aComb 0 = 0 := by decide
    have h1 : A001316 1 = 2 := A001316_one
    have h2 : A006046 1 = 1 := A006046_one
    omega
  · have ha : 1 ≤ aComb n := by
      have hmono : ∀ m ≥ 1, 1 ≤ aComb m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases hm0 : m = 0
          · subst hm0; decide
          · have hsplit : aComb (m + 1) = aComb m + deltaComb (m + 1) := rfl
            have := ihm (by omega)
            omega
      exact hmono n (by omega)
    omega

/-! ### Original OEIS A262260 Recurrence (A, B, C, D Coefficients) -/

/-- Coefficient `A` in the OEIS A262260 recurrence:
    `A001316(n - 1)` when `n ≡ 1 (mod 2)`, and `0` otherwise. -/
def coeffA (n : Nat) : Nat :=
  if n % 2 = 1 then A001316 (n - 1) else 0

/-- Coefficient `B` in the OEIS A262260 recurrence:
    `A001316(n - 3)` when `n ≡ 3 (mod 4)`, and `0` otherwise. -/
def coeffB (n : Nat) : Nat :=
  if n % 4 = 3 then A001316 (n - 3) else 0

/-- Coefficient `C` in the OEIS A262260 recurrence:
    `B - 1` when `n ≡ 7 (mod 8)`, and `0` otherwise. -/
def coeffC (n : Nat) : Nat :=
  if n % 8 = 7 then coeffB n - 1 else 0

/-- Coefficient `D` in the OEIS A262260 recurrence:
    `A001316((n + 1 - m) / 8) - 1` when `n ≡ 7 (mod 8)` (where `m` is the highest
    power of 2 `≤ n + 1`), and `0` otherwise. -/
def coeffD (n : Nat) : Nat :=
  if n % 8 = 7 then A001316 ((n + 1 - highestPow2Le (n + 1)) / 8) - 1 else 0

/-- For `x ≥ 2`, `Nat.log2 x = Nat.log2 (x / 2) + 1`. -/
theorem log2_eq_succ_div_two {x : Nat} (hx : 2 ≤ x) :
    Nat.log2 x = Nat.log2 (x / 2) + 1 := by
  have hne : x ≠ 0 := by omega
  have hne2 : x / 2 ≠ 0 := by omega
  have hle : Nat.log2 (x / 2) + 1 ≤ Nat.log2 x := by
    rw [Nat.le_log2 hne, Nat.pow_succ]
    have := Nat.log2_self_le hne2
    omega
  have hlt : Nat.log2 x < Nat.log2 (x / 2) + 2 := by
    rw [Nat.log2_lt hne]
    have h1 : x / 2 < 2 ^ (Nat.log2 (x / 2) + 1) := Nat.lt_log2_self
    have h2 : 2 ^ (Nat.log2 (x / 2) + 2) = 2 * 2 ^ (Nat.log2 (x / 2) + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  omega

/-- Removing the highest 1-bit of `x ≥ 1` decreases `popcount` by 1. -/
theorem popcount_sub_highestPow2Le {x : Nat} (hx : x ≠ 0) :
    1 ≤ popcount x ∧ popcount (x - highestPow2Le x) = popcount x - 1 := by
  unfold highestPow2Le
  simp only [hx, ↓reduceIte]
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx1 : x = 1
    · subst hx1
      have hlog : Nat.log2 1 = 0 := by decide
      rw [hlog, Nat.pow_zero, Nat.sub_self, popcount_one, popcount_zero]
      omega
    · have hlt : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by omega)
      have hne2 : x / 2 ≠ 0 := by omega
      have hlog : Nat.log2 x = Nat.log2 (x / 2) + 1 := log2_eq_succ_div_two (by omega)
      rcases ih (x / 2) hlt hne2 with ⟨h1, hpc⟩
      have hge : 2 ^ Nat.log2 (x / 2) ≤ x / 2 := Nat.log2_self_le hne2
      rcases Nat.mod_two_eq_zero_or_one x with hev | hodd
      · have hsub : x - 2 ^ Nat.log2 x = 2 * (x / 2 - 2 ^ Nat.log2 (x / 2)) := by
          rw [hlog, Nat.pow_succ]; omega
        have hpc_x : popcount x = popcount (x / 2) := by
          have h1 : x = 2 * (x / 2) := by omega
          have h := popcount_two_mul (x / 2)
          rwa [← h1] at h
        rw [hsub, popcount_two_mul, hpc, hpc_x]
        omega
      · have hsub : x - 2 ^ Nat.log2 x = 2 * (x / 2 - 2 ^ Nat.log2 (x / 2)) + 1 := by
          rw [hlog, Nat.pow_succ]; omega
        have hpc_x : popcount x = popcount (x / 2) + 1 := by
          have h1 : x = 2 * (x / 2) + 1 := by omega
          have h := popcount_two_mul_add_one (x / 2)
          rwa [← h1] at h
        rw [hsub, popcount_two_mul_add_one, hpc, hpc_x]
        omega

/-- For `n % 8 = 7`, `coeffD n = A088512 (n + 1)`. -/
theorem coeffD_eq_A088512 {n : Nat} (h8 : n % 8 = 7) :
    coeffD n = A088512 (n + 1) := by
  unfold coeffD A088512 A001316
  simp only [h8, Nat.succ_ne_zero, ↓reduceIte]
  have h8dvd : 8 ∣ n + 1 := by omega
  have hge8 : 8 ≤ n + 1 := by omega
  have hlog3 : 3 ≤ Nat.log2 (n + 1) := by
    have : 2 ^ 3 ≤ n + 1 := by omega
    exact (Nat.le_log2 (Nat.succ_ne_zero n)).mpr this
  have h8_pow : 8 ∣ highestPow2Le (n + 1) := by
    unfold highestPow2Le
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine ⟨2 ^ (Nat.log2 (n + 1) - 3), ?_⟩
    have : 8 * 2 ^ (Nat.log2 (n + 1) - 3) = 2 ^ 3 * 2 ^ (Nat.log2 (n + 1) - 3) := rfl
    rw [this, ← Nat.pow_add, Nat.add_sub_of_le hlog3]
  have h8_sub : 8 ∣ (n + 1 - highestPow2Le (n + 1)) := by
    rcases h8dvd with ⟨q1, hq1⟩
    rcases h8_pow with ⟨q2, hq2⟩
    refine ⟨q1 - q2, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hpc_div8 : popcount ((n + 1 - highestPow2Le (n + 1)) / 8) =
      popcount (n + 1 - highestPow2Le (n + 1)) := by
    rcases h8_sub with ⟨q, hq⟩
    rw [hq, Nat.mul_div_right _ (by omega : 0 < 8)]
    have h8q : 8 * q = 2 * (2 * (2 * q)) := by omega
    rw [h8q, popcount_two_mul, popcount_two_mul, popcount_two_mul]
  rw [hpc_div8, (popcount_sub_highestPow2Le (Nat.succ_ne_zero n)).2]

/-- **Formula 3 (Original OEIS A262260 recurrence, corrected)**:
    `aComb 0 = 0`, `aComb 1 = 1`, and for all `n > 1`:
    `aComb n = aComb (n - 1) + coeffA n + coeffB n + coeffC n - coeffD n`. -/
theorem aComb_oeis_recurrence {n : Nat} (hn : 1 < n) :
    aComb n = aComb (n - 1) + coeffA n + coeffB n + coeffC n - coeffD n := by
  rw [aComb_recurrence_simplified (by omega)]
  have hdiff : A001316 n - A001316 (n + 1) / 2 = coeffA n + coeffB n + coeffC n - coeffD n ∧
      coeffD n ≤ coeffA n + coeffB n + coeffC n ∧
      A001316 (n + 1) / 2 ≤ A001316 n := by
    have hle_base : A001316 (n + 1) / 2 ≤ A001316 n := by
      unfold A001316
      rcases popcount_succ n with ⟨_, hpc⟩
      rw [hpc, Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2)]
      exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    by_cases h2 : n % 2 = 0
    · -- Even n: all terms are 0
      have hA : coeffA n = 0 := by unfold coeffA; simp [show n % 2 ≠ 1 by omega]
      have hB : coeffB n = 0 := by unfold coeffB; simp [show n % 4 ≠ 3 by omega]
      have hC : coeffC n = 0 := by unfold coeffC; simp [show n % 8 ≠ 7 by omega]
      have hD : coeffD n = 0 := by unfold coeffD; simp [show n % 8 ≠ 7 by omega]
      have hv0 : v2 (n + 1) = 0 := by
        unfold v2
        rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero n))]
        simp [show (n + 1) % 2 ≠ 0 by omega]
      have hpc := (popcount_succ n).2
      rw [hv0, Nat.sub_zero] at hpc
      have heq : A001316 (n + 1) / 2 = A001316 n := by
        unfold A001316
        rw [hpc, Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2)]
      rw [hA, hB, hC, hD, heq]
      omega
    · have h2' : n % 2 = 1 := by omega
      have hA_val : coeffA n = 2 ^ (popcount n - 1) := by
        unfold coeffA A001316
        simp only [h2', ↓reduceIte]
        have hdvd1 : 2 ^ 1 ∣ n + 1 := by omega
        have := (popcount_sub_two_pow_sub_one hdvd1).2
        simpa using congrArg (2 ^ ·) this
      have hpc_ge1 : 1 ≤ popcount n := (popcount_sub_two_pow_sub_one (k := 1) (by omega)).1
      by_cases h4 : n % 4 = 1
      · -- n ≡ 1 (mod 4): v2(n+1) = 1
        have hB : coeffB n = 0 := by unfold coeffB; simp [show n % 4 ≠ 3 by omega]
        have hC : coeffC n = 0 := by unfold coeffC; simp [show n % 8 ≠ 7 by omega]
        have hD : coeffD n = 0 := by unfold coeffD; simp [show n % 8 ≠ 7 by omega]
        have hv1 : v2 (n + 1) = 1 := by
          have h1 : 1 ≤ v2 (n + 1) := (two_pow_dvd_iff_le_v2 (Nat.succ_ne_zero n)).mp (by omega)
          have h2 : ¬ (2 ≤ v2 (n + 1)) := by
            intro hge
            have := (two_pow_dvd_iff_le_v2 (Nat.succ_ne_zero n)).mpr hge
            omega
          omega
        have hpc := (popcount_succ n).2
        rw [hv1] at hpc
        have hrhs : A001316 (n + 1) / 2 = 2 ^ (popcount n - 1) := by
          unfold A001316
          rw [hpc, Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2)]
        have hlhs : A001316 n = 2 * 2 ^ (popcount n - 1) := by
          unfold A001316
          have hpow : 2 ^ ((popcount n - 1) + 1) = 2 * 2 ^ (popcount n - 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have h1 : (popcount n - 1) + 1 = popcount n := by omega
          rwa [h1] at hpow
        rw [hA_val, hB, hC, hD, hlhs, hrhs]
        omega
      · have h4' : n % 4 = 3 := by omega
        have hpc_ge2 : 2 ≤ popcount n := (popcount_sub_two_pow_sub_one (k := 2) (by omega)).1
        have hB_val : coeffB n = 2 ^ (popcount n - 2) := by
          unfold coeffB A001316
          simp only [h4', ↓reduceIte]
          have hdvd2 : 2 ^ 2 ∣ n + 1 := by omega
          have := (popcount_sub_two_pow_sub_one hdvd2).2
          simpa using congrArg (2 ^ ·) this
        by_cases h8 : n % 8 = 3
        · -- n ≡ 3 (mod 8): v2(n+1) = 2
          have hC : coeffC n = 0 := by unfold coeffC; simp [show n % 8 ≠ 7 by omega]
          have hD : coeffD n = 0 := by unfold coeffD; simp [show n % 8 ≠ 7 by omega]
          have hv2 : v2 (n + 1) = 2 := by
            have h1 : 2 ≤ v2 (n + 1) := (two_pow_dvd_iff_le_v2 (Nat.succ_ne_zero n)).mp (by omega)
            have h2 : ¬ (3 ≤ v2 (n + 1)) := by
              intro hge
              have := (two_pow_dvd_iff_le_v2 (Nat.succ_ne_zero n)).mpr hge
              omega
            omega
          have hpc := (popcount_succ n).2
          rw [hv2] at hpc
          have hrhs : A001316 (n + 1) / 2 = 2 ^ (popcount n - 2) := by
            unfold A001316
            rw [hpc, Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2)]
          have hA2 : 2 ^ (popcount n - 1) = 2 * 2 ^ (popcount n - 2) := by
            have hpow : 2 ^ ((popcount n - 2) + 1) = 2 * 2 ^ (popcount n - 2) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            have h1 : (popcount n - 2) + 1 = popcount n - 1 := by omega
            rwa [h1] at hpow
          have hlhs : A001316 n = 4 * 2 ^ (popcount n - 2) := by
            unfold A001316
            have hpow : 2 ^ ((popcount n - 2) + 2) = 4 * 2 ^ (popcount n - 2) := by
              rw [Nat.pow_add, Nat.mul_comm]
            have h1 : (popcount n - 2) + 2 = popcount n := by omega
            rwa [h1] at hpow
          rw [hA_val, hB_val, hC, hD, hA2, hlhs, hrhs]
          omega
        · -- n ≡ 7 (mod 8): v2(n+1) ≥ 3
          have h8' : n % 8 = 7 := by omega
          have hC_val : coeffC n = 2 ^ (popcount n - 2) - 1 := by
            unfold coeffC; simp only [h8', ↓reduceIte, hB_val]
          have hD_val : coeffD n = A001316 (n + 1) / 2 - 1 := by
            rw [coeffD_eq_A088512 h8']
            unfold A088512 A001316
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            rcases popcount_succ n with ⟨_, hpc⟩
            rw [hpc, Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2)]
            simp
          have hA2 : 2 ^ (popcount n - 1) = 2 * 2 ^ (popcount n - 2) := by
            have hpow : 2 ^ ((popcount n - 2) + 1) = 2 * 2 ^ (popcount n - 2) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            have h1 : (popcount n - 2) + 1 = popcount n - 1 := by omega
            rwa [h1] at hpow
          have hlhs : A001316 n = 4 * 2 ^ (popcount n - 2) := by
            unfold A001316
            have hpow : 2 ^ ((popcount n - 2) + 2) = 4 * 2 ^ (popcount n - 2) := by
              rw [Nat.pow_add, Nat.mul_comm]
            have h1 : (popcount n - 2) + 2 = popcount n := by omega
            rwa [h1] at hpow
          have hpos_b : 1 ≤ 2 ^ (popcount n - 2) := Nat.two_pow_pos _
          have hpos_d : 1 ≤ A001316 (n + 1) / 2 := by
            unfold A001316
            rcases popcount_succ n with ⟨_, hpc⟩
            rw [hpc, Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2)]
            exact Nat.two_pow_pos _
          rw [hlhs] at hle_base
          rw [hA_val, hB_val, hC_val, hD_val, hA2, hlhs]
          omega
  omega

/-- Base cases of A262260. -/
theorem aComb_zero : aComb 0 = 0 := by decide
theorem aComb_one : aComb 1 = 1 := by decide

/-- Sanity check: first 16 values of A262260 match OEIS. -/
theorem aComb_first_values :
    [aComb 0, aComb 1, aComb 2, aComb 3, aComb 4, aComb 5, aComb 6, aComb 7,
     aComb 8, aComb 9, aComb 10, aComb 11, aComb 12, aComb 13, aComb 14, aComb 15] =
    [0, 1, 1, 4, 4, 6, 6, 13, 13, 15, 15, 21, 21, 25, 25, 40] := by decide

end A262260
