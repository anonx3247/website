import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace GIterateOnGoodPow13

open Function

noncomputable def g (n : ℕ) : ℕ :=
  if 4 ∣ n then 13 * (n / 12) else n

lemma pow_two_mul_succ (k : ℕ) : 2^(2*k+3) = 4 * 2^(2*k+1) := by
  have hexp : 2*k + 3 = (2*k + 1) + 2 := by omega
  calc
    2^(2*k+3) = 2^((2*k+1)+2) := by simp [hexp]
    _ = 2^(2*k+1) * 2^2 := by simp [pow_add]
    _ = 2^(2*k+1) * 4 := by norm_num
    _ = 4 * 2^(2*k+1) := by ac_rfl

lemma pow_three_succ (ℓ : ℕ) : 3^(ℓ+1) = 3^ℓ * 3 := by
  simp [pow_succ]

lemma div_twelve_of_pow_mul (k ℓ m : ℕ) :
    (2^(2*k+3) * 3^(ℓ+1) * m) / 12 = 2^(2*k+1) * 3^ℓ * m := by
  classical
  have h2 := pow_two_mul_succ k
  have h3 := pow_three_succ ℓ
  have h12 : (12:ℕ) = 4*3 := by decide
  have hnum : 2^(2*k+3) * 3^(ℓ+1) * m = 12 * (2^(2*k+1) * 3^ℓ) * m := by
    rw [h2, h3, h12]
    ac_rfl
  calc
    (2^(2*k+3) * 3^(ℓ+1) * m) / 12
        = (12 * (2^(2*k+1) * 3^ℓ) * m) / 12 := by simp [hnum]
    _ = (2^(2*k+1) * 3^ℓ) * m := by
        have : (12 * ((2^(2*k+1) * 3^ℓ) * m)) / 12 = (2^(2*k+1) * 3^ℓ) * m :=
          Nat.mul_div_right ((2^(2*k+1) * 3^ℓ) * m) (by decide : 0 < (12:ℕ))
        simpa [Nat.mul_assoc] using this
    _ = 2^(2*k+1) * 3^ℓ * m := by ac_rfl

lemma dvd_twelve_pow_mul (k ℓ m : ℕ) : 12 ∣ 2^(2*k+3) * 3^(ℓ+1) * m := by
  refine ⟨2^(2*k+1) * 3^ℓ * m, ?_⟩
  have h2 := pow_two_mul_succ k
  have h3 := pow_three_succ ℓ
  have h12 : (12:ℕ) = 4*3 := by decide
  rw [h12, h2, h3]
  ac_rfl

lemma dvd_four_pow_mul (k ℓ m : ℕ) : 4 ∣ 2^(2*k+3) * 3^(ℓ+1) * m := by
  refine ⟨2^(2*k+1) * 3^(ℓ+1) * m, ?_⟩
  have h2 := pow_two_mul_succ k
  rw [h2]
  ac_rfl

lemma g_of_pow_mul (k ℓ m : ℕ) :
    g (2^(2*k+3) * 3^(ℓ+1) * m) = 13 * (2^(2*k+1) * 3^ℓ * m) := by
  have h4 : 4 ∣ 2^(2*k+3) * 3^(ℓ+1) * m := dvd_four_pow_mul k ℓ m
  simp [g, h4, div_twelve_of_pow_mul]

/-- Extension: pull out an external factor `13^t`.

Since `12 ∣ (2^(2*k+3)*3^(ℓ+1)*m)`, we can rewrite division by 12 through multiplication.
-/
lemma g_of_pow_mul_mul_pow13 (t k ℓ m : ℕ) :
    g (13^t * (2^(2*k+3) * 3^(ℓ+1) * m)) = 13^(t+1) * (2^(2*k+1) * 3^ℓ * m) := by
  set N : ℕ := 2^(2*k+3) * 3^(ℓ+1) * m
  have h4 : 4 ∣ 13^t * N := by
    -- `4 ∣ N`
    have : 4 ∣ N := by
      -- `4 ∣ 2^(2*k+3)` hence divides `N`
      have : 4 ∣ 2^(2*k+3) := by
        refine ⟨2^(2*k+1), by simpa [pow_two_mul_succ (k:=k)]⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this (3^(ℓ+1))) m
    exact dvd_mul_of_dvd_right this (13^t)
  have h12 : 12 ∣ N := dvd_twelve_pow_mul k ℓ m

  -- first, unfold `g` using `h4`
  have hg : g (13^t * N) = 13 * ((13^t * N) / 12) := by
    simp [g, h4]

  -- commute multiplication by `13^t` with division by 12
  have hdiv : (13^t * N) / 12 = 13^t * (N / 12) := by
    simpa [Nat.mul_assoc] using (Nat.mul_div_assoc (m := 13^t) (n := N) (k := 12) h12)

  -- finish
  rw [hg, hdiv, div_twelve_of_pow_mul (k := k) (ℓ := ℓ) (m := m)]
  -- now it's just associativity and `pow_succ`
  simp [N, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

end GIterateOnGoodPow13
