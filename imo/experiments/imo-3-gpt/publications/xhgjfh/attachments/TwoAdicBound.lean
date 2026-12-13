import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

open Nat

namespace TwoAdicBound

/-- For positive even , any power of two dividing  is at most . -/
theorem two_pow_le_four_mul (n k : ℕ) (hn : 0 < n) (hneven : Even n)
    (hk : 2^k ∣ 3^n - 1) : 2^k ≤ 4*n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn

  have h3n : 3^n - 1 ≠ 0 := by
    rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨m, rfl⟩
    have h1 : 1 ≤ 3^m := Nat.one_le_pow m 3 (by decide)
    have hge : 3 ≤ 3^m * 3 := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using (Nat.mul_le_mul_right 3 h1)
    have : 3 ≤ 3^m.succ := by
      simpa [pow_succ] using hge
    exact Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (by decide : 1 < 3) this)

  have hk_le : k ≤ padicValNat 2 (3^n - 1) := by
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact (padicValNat_dvd_iff_le (p := 2) (a := 3^n - 1) (n := k) h3n).1 (by
      simpa using hk)

  have hv2 : padicValNat 2 (3^n - 1) = padicValNat 2 n + 2 := by
    have hxy : 2 ∣ (3:ℕ) - 1 := by decide
    have hx : ¬ 2 ∣ (3:ℕ) := by decide
    have h := padicValNat.pow_two_sub_pow (x := 3) (y := 1)
      (hyx := by decide) (hxy := hxy) (hx := hx) (hn := hn0) (hneven := hneven)
    have h' : padicValNat 2 (3^n - 1) + 1 = padicValNat 2 4 + padicValNat 2 2 + padicValNat 2 n := by
      simpa using h
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    have h4 : padicValNat 2 4 = 2 := by
      simpa [pow_two] using (padicValNat.prime_pow (p := 2) 2)
    have h2 : padicValNat 2 2 = 1 := by
      simpa using (padicValNat.prime_pow (p := 2) 1)
    have h'' : padicValNat 2 (3^n - 1) + 1 = padicValNat 2 n + 3 := by
      simpa [h4, h2, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h'
    have hs : Nat.succ (padicValNat 2 (3^n - 1)) = Nat.succ (padicValNat 2 n + 2) := by
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using h''
    exact Nat.succ_inj.1 hs

  have hpowle : 2^k ≤ 2^(padicValNat 2 n + 2) := by
    have : k ≤ padicValNat 2 n + 2 := by
      calc
        k ≤ padicValNat 2 (3^n - 1) := hk_le
        _ = padicValNat 2 n + 2 := hv2
    exact pow_le_pow_right' (by decide : (1:ℕ) ≤ 2) this

  have hpow : 2^(padicValNat 2 n + 2) = 4 * 2^(padicValNat 2 n) := by
    simp [pow_add, pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

  have hdiv : 2^(padicValNat 2 n) ∣ n := pow_padicValNat_dvd (p := 2) (n := n)
  have hle : 2^(padicValNat 2 n) ≤ n := le_of_dvd hn hdiv

  calc
    2^k ≤ 2^(padicValNat 2 n + 2) := hpowle
    _ = 4 * 2^(padicValNat 2 n) := hpow
    _ ≤ 4 * n := by gcongr
    _ = 4*n := by ring

end TwoAdicBound
