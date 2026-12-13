import Math.BonzaTwoPowerBound
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Bonza functions: `f(3)=1` implies the sharp bound `f(n) ≤ 4n`

This file shows that the hypothesis used in `Math.BonzaTwoPowerBound`
(all odd primes map to `1`) follows from the single assumption `f(3)=1`.

Thus, in the `f(3)=1` branch, we get the sharp linear bound `f(n) ≤ 4n`.
-/

namespace Bonza

open Nat

variable {f : ℕ → ℕ}

/-- If `p` is prime and `p ≠ 2`, then `p ∤ 3^p - 1`. -/
lemma prime_not_dvd_three_pow_prime_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ 3^p - 1 := by
  intro h
  haveI : Fact p.Prime := ⟨hp⟩
  have hle : 1 ≤ 3^p := one_le_pow_of_one_le' (a := 3) (by decide : (1:ℕ) ≤ 3) p
  have hmod' : (1 : ℕ) ≡ 3^p [MOD p] := (Nat.modEq_iff_dvd' hle).2 h
  have hmod : 3^p ≡ (1 : ℕ) [MOD p] := hmod'.symm
  have hcast : ((3^p : ℕ) : ZMod p) = (1 : ZMod p) := by
    simpa using (ZMod.natCast_eq_natCast_iff (a := 3^p) (b := 1) (c := p)).2 hmod
  have h31 : (3 : ZMod p) = 1 := by
    simpa using hcast
  have hz' : (3 : ZMod p) - 1 = (1 : ZMod p) - 1 := congrArg (fun x => x - 1) h31
  have hz : (2 : ZMod p) = 0 := by
    -- `norm_num` handles numeral subtraction in `ZMod`.
    have : (3 : ZMod p) - 1 = (2 : ZMod p) := by norm_num
    -- rewrite `hz'` using this
    -- RHS is `0`
    simpa [this] using hz'
  have hpdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
  have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hpdvd2
  have hp_ge2 : 2 ≤ p := hp.two_le
  exact hp2 (le_antisymm hp_le2 hp_ge2)

/-- If `f` is bonza and `f(3)=1`, then every odd prime maps to `1`. -/
theorem all_odd_primes_eq_one_of_f3_eq_one (hf : Bonza f) (h3 : f 3 = 1) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → f p = 1 := by
  intro p hp hp2
  by_cases hp3 : p = 3
  · subst hp3
    simpa using h3
  have hp0 : 0 < p := hp.pos

  -- show `f(p) ∣ p^p`
  have hfpdiv : f p ∣ p^p := by
    have hdivZ : (f p : ℤ) ∣ (p : ℤ)^p - (f p : ℤ)^(f p) := hf.1 p p hp0 hp0
    have hpow : (f p : ℤ) ∣ (f p : ℤ)^(f p) := by
      have hfp0 : f p ≠ 0 := Nat.ne_of_gt (hf.2 p hp0)
      exact dvd_pow_self (f p : ℤ) (hn := by
        intro hn
        exact hfp0 (by simpa using hn))
    have hz : (f p : ℤ) ∣ (p : ℤ)^p := by
      have := dvd_add hdivZ hpow
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    exact Int.ofNat_dvd.mp (by simpa using hz)

  -- since `p` is prime, `f(p)` must be `p^k` with `k ≤ p`
  rcases (Nat.dvd_prime_pow hp (i := f p) (m := p)).1 (by simpa using hfpdiv) with ⟨k, hk, hkEq⟩
  cases k with
  | zero =>
      simpa [hkEq]
  | succ k =>
      have hkEq' : f p = p ^ (Nat.succ k) := hkEq
      have hpdvd : p ∣ f p := by
        rw [hkEq']
        exact dvd_pow_self p (Nat.succ_ne_zero k)

      -- bonza at `(a,b)=(p,3)` and `f(3)=1` gives `f(p) ∣ 3^p - 1`
      have hdivZ : (f p : ℤ) ∣ (3 : ℤ)^p - (f 3 : ℤ)^(f p) := hf.1 p 3 hp0 (by decide)
      have hdivZ' : (f p : ℤ) ∣ (3 : ℤ)^p - 1 := by
        simpa [h3] using hdivZ

      have hle : 1 ≤ 3^p := one_le_pow_of_one_le' (a := 3) (by decide : (1:ℕ) ≤ 3) p
      have hz : (f p : ℤ) ∣ ((3^p - 1 : ℕ) : ℤ) := by
        have hzEq : (3 : ℤ)^p - 1 = ((3^p - 1 : ℕ) : ℤ) := by
          have : ((3 : ℤ)^p) = (3^p : ℤ) := by simpa [Nat.cast_pow]
          calc
            (3 : ℤ)^p - 1 = (3^p : ℤ) - (1:ℤ) := by simpa [this]
            _ = ((3^p - 1 : ℕ) : ℤ) := by
                  simpa using (Int.ofNat_sub hle).symm
        -- rewrite the goal to match `hdivZ'` (avoid heavy simp).
        -- goal: `f p ∣ ((3^p-1):ℤ)`
        -- after rewriting it becomes exactly `hdivZ'`.
        rw [← hzEq]
        exact hdivZ'

      have hdivN : f p ∣ 3^p - 1 := Int.ofNat_dvd.mp hz
      have hp_div : p ∣ 3^p - 1 := dvd_trans hpdvd hdivN
      exact False.elim ((prime_not_dvd_three_pow_prime_sub_one (p := p) hp hp2) hp_div)

/-- Therefore, `Math.BonzaTwoPowerBound` applies, giving `f(n) ≤ 4n`. -/
theorem linear_bound_of_f3_eq_one (hf : Bonza f) (h3 : f 3 = 1) :
    ∀ n : ℕ, 0 < n → f n ≤ 4 * n := by
  exact Bonza.linear_bound_of_all_odd_primes_eq_one (f := f) hf
    (all_odd_primes_eq_one_of_f3_eq_one (f := f) hf h3)

end Bonza
