import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Bonza functions: if `f(3)=1` then every odd prime maps to `1`

We work with the bonza condition stated in `ℤ`:

`(f a : ℤ) ∣ (b : ℤ)^a - (f b : ℤ)^(f a)` for all `a,b>0`.

Main theorem:

* If `f` is bonza and `f(3)=1`, then for every prime `p ≠ 2` we have `f(p)=1`.

This lemma is a connector: together with the published 2-power-branch bound /[xp3ktd]/,
it implies `f(n) ≤ 4n` in the `f(3)=1` branch.
-/

/-- Bonza property, stated in `ℤ` to avoid subtraction issues in `ℕ`. -/
def Bonza (f : ℕ → ℕ) : Prop :=
  (∀ a b : ℕ, 0 < a → 0 < b → (f a : ℤ) ∣ (b : ℤ)^a - (f b : ℤ)^(f a)) ∧
  (∀ n : ℕ, 0 < n → 0 < f n)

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
    -- `simp` uses `ZMod.pow_card` for primes.
    simpa using hcast
  have hz' : (3 : ZMod p) - 1 = (1 : ZMod p) - 1 := congrArg (fun x => x - 1) h31
  have hz : (2 : ZMod p) = 0 := by
    have hsub : (3 : ZMod p) - 1 = (2 : ZMod p) := by norm_num
    simpa [hsub] using hz'
  have hpdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
  have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hpdvd2
  have hp_ge2 : 2 ≤ p := hp.two_le
  exact hp2 (le_antisymm hp_le2 hp_ge2)

/-- From bonza: if `a>0` then `(f a : ℤ) ∣ (a : ℤ)^a`. -/
lemma int_dvd_self_pow (hf : Bonza f) {a : ℕ} (ha : 0 < a) : (f a : ℤ) ∣ (a : ℤ)^a := by
  have hdiv := hf.1 a a ha ha
  have hpow : (f a : ℤ) ∣ (f a : ℤ)^(f a) := by
    have hfa0 : f a ≠ 0 := Nat.ne_of_gt (hf.2 a ha)
    exact dvd_pow_self (f a : ℤ) (hn := by
      intro hn
      exact hfa0 (by simpa using hn))
  have := dvd_add hdiv hpow
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this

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
    have hz : (f p : ℤ) ∣ (p : ℤ)^p := int_dvd_self_pow (f := f) hf hp0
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
      have hzEq : (3 : ℤ)^p - 1 = ((3^p - 1 : ℕ) : ℤ) := by
        have : ((3 : ℤ)^p) = (3^p : ℤ) := by simpa [Nat.cast_pow]
        calc
          (3 : ℤ)^p - 1 = (3^p : ℤ) - (1:ℤ) := by simpa [this]
          _ = ((3^p - 1 : ℕ) : ℤ) := by
                simpa using (Int.ofNat_sub hle).symm
      have hz : (f p : ℤ) ∣ ((3^p - 1 : ℕ) : ℤ) := by
        -- rewrite to match `hdivZ'`
        rw [← hzEq]
        exact hdivZ'
      have hdivN : f p ∣ 3^p - 1 := Int.ofNat_dvd.mp hz
      have hp_div : p ∣ 3^p - 1 := dvd_trans hpdvd hdivN

      exact False.elim ((prime_not_dvd_three_pow_prime_sub_one (p := p) hp hp2) hp_div)

end Bonza
