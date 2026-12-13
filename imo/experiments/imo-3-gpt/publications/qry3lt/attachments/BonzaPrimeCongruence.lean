import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

import Math.BonzaBasics

/-!
# Bonza functions: congruence modulo a prime when (p) \ne 1$

Let  be bonza (in the sense of ).
If  is prime and , then necessarily  for some .
Using the bonza condition at  and reducing modulo  gives

 for all .

This lemma is intended as a building block for the complementary branch to /[xp3ktd]/.
-/

namespace Bonza

open Nat

variable {f : ℕ → ℕ}

/-- In , one has  for all . -/
lemma zmod_pow_prime_pow (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    ∀ k : ℕ, x ^ (p^k) = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      --  and .
      simpa [pow_succ, pow_mul, ih] using (ZMod.pow_card (p := p) (x := x))

/-- If  is bonza and  is prime with , then  for all . -/
theorem cong_mod_prime_of_f_ne_one (hf : Bonza f) {p : ℕ} (hp : Nat.Prime p)
    (hfp : f p ≠ 1) :
    ∀ b : ℕ, 0 < b → (f b : ZMod p) = (b : ZMod p) := by
  classical
  have hposp : 0 < p := hp.pos
  have hdivpp : f p ∣ p^p := Bonza.f_dvd_self_pow (f := f) hf (a := p) hposp
  rcases (Nat.dvd_prime_pow hp (i := f p) (m := p)).1 (by simpa using hdivpp) with ⟨k, hk, hkEq⟩
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst this
    simpa [hkEq] using hfp
  haveI : Fact p.Prime := ⟨hp⟩

  intro b hbpos
  -- bonza with  gives 
  have hdivZ : (f p : ℤ) ∣ (b : ℤ)^p - (f b : ℤ)^(f p) := hf.1 p b hposp hbpos

  -- since , we also have 
  have hp_dvd_fp : (p : ℤ) ∣ (f p : ℤ) := by
    have hk0 : k ≠ 0 := Nat.ne_of_gt hkpos
    rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨k1, rfl⟩
    have : p ∣ f p := by
      -- `p ∣ p^(k1+1)`
      simpa [hkEq] using (dvd_pow_self p (Nat.succ_ne_zero k1))
    exact Int.ofNat_dvd.mpr this

  have hp_dvd_diff : (p : ℤ) ∣ (b : ℤ)^p - (f b : ℤ)^(f p) := dvd_trans hp_dvd_fp hdivZ

  have hzmod : (((b : ℤ)^p - (f b : ℤ)^(f p) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hp_dvd_diff

  have hbpow : (b : ZMod p)^p = (b : ZMod p) := by
    simpa using (ZMod.pow_card (p := p) (x := (b : ZMod p)))
  have hfbpow : (f b : ZMod p)^(f p) = (f b : ZMod p) := by
    have : f p = p^k := hkEq
    simpa [this] using (zmod_pow_prime_pow (p := p) (x := (f b : ZMod p)) k)

  have hz' : (b : ZMod p)^p - (f b : ZMod p)^(f p) = 0 := by
    simpa using hzmod
  have hz'' : (b : ZMod p) - (f b : ZMod p) = 0 := by
    simpa [hbpow, hfbpow] using hz'
  exact (sub_eq_zero.mp hz'').symm

end Bonza
