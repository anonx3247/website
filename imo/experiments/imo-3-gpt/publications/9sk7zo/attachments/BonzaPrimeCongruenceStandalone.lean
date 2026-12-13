import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-- Bonza property, stated in  to avoid subtraction issues in . -/
def Bonza (f : ℕ → ℕ) : Prop :=
  (∀ a b : ℕ, 0 < a → 0 < b → (f a : ℤ) ∣ (b : ℤ) ^ a - (f b : ℤ) ^ (f a)) ∧
  (∀ n : ℕ, 0 < n → 0 < f n)

namespace Bonza

open Nat

variable {f : ℕ → ℕ}

/-- From bonza: if  then . -/
lemma int_dvd_self_pow (hf : Bonza f) {a : ℕ} (ha : 0 < a) : (f a : ℤ) ∣ (a : ℤ) ^ a := by
  have hdiv := hf.1 a a ha ha
  have hpow : (f a : ℤ) ∣ (f a : ℤ) ^ (f a) := by
    have hfa0 : f a ≠ 0 := Nat.ne_of_gt (hf.2 a ha)
    exact dvd_pow_self (f a : ℤ) (hn := by
      intro hn
      exact hfa0 (by simpa using hn))
  have := dvd_add hdiv hpow
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this

/-- In , one has  for all . -/
lemma zmod_pow_prime_pow (p : ℕ) [Fact p.Prime] (x : ZMod p) : ∀ k : ℕ, x ^ (p ^ k) = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        x ^ (p ^ (k + 1)) = x ^ (p ^ k * p) := by simp [pow_succ]
        _ = (x ^ (p ^ k)) ^ p := by simp [pow_mul]
        _ = x ^ (p ^ k) := by
            simpa using (ZMod.pow_card (p := p) (x := x ^ (p ^ k)))
        _ = x := ih

/--
If  is prime and , then for all  we have
.
-/
theorem cong_mod_prime_of_f_ne_one (hf : Bonza f) {p : ℕ} (hp : Nat.Prime p) (hfp : f p ≠ 1) :
    ∀ b : ℕ, 0 < b → (f b : ZMod p) = (b : ZMod p) := by
  classical
  have hposp : 0 < p := hp.pos

  have hfpdiv : f p ∣ p ^ p := by
    have hz : (f p : ℤ) ∣ (p : ℤ) ^ p := int_dvd_self_pow (f := f) hf hposp
    exact Int.ofNat_dvd.mp (by simpa using hz)
  rcases (Nat.dvd_prime_pow hp (i := f p) (m := p)).1 (by simpa using hfpdiv) with ⟨k, hk, hkEq⟩
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst this
    simpa [hkEq] using hfp

  haveI : Fact p.Prime := ⟨hp⟩

  intro b hbpos

  have hdivZ : (f p : ℤ) ∣ (b : ℤ) ^ p - (f b : ℤ) ^ (f p) := hf.1 p b hposp hbpos

  have hp_dvd_fp : (p : ℤ) ∣ (f p : ℤ) := by
    have hk0 : k ≠ 0 := Nat.ne_of_gt hkpos
    rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨k1, rfl⟩
    have : p ∣ f p := by
      simpa [hkEq] using (dvd_pow_self p (Nat.succ_ne_zero k1))
    exact Int.ofNat_dvd.mpr this

  have hp_dvd_diff : (p : ℤ) ∣ (b : ℤ) ^ p - (f b : ℤ) ^ (f p) := dvd_trans hp_dvd_fp hdivZ

  have hzmod : (((b : ℤ) ^ p - (f b : ℤ) ^ (f p) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hp_dvd_diff

  have hbpow : (b : ZMod p) ^ p = (b : ZMod p) := by
    simpa using (ZMod.pow_card (p := p) (x := (b : ZMod p)))
  have hfbpow : (f b : ZMod p) ^ (f p) = (f b : ZMod p) := by
    simpa [hkEq] using (zmod_pow_prime_pow (p := p) (x := (f b : ZMod p)) k)

  have hz' : (b : ZMod p) ^ p - (f b : ZMod p) ^ (f p) = 0 := by
    simpa using hzmod
  have hz'' : (b : ZMod p) - (f b : ZMod p) = 0 := by
    simpa [hbpow, hfbpow] using hz'

  exact (sub_eq_zero.mp hz'').symm

end Bonza
