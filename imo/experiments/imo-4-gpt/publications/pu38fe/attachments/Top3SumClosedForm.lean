import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

namespace Math.DivisorSequence

def top3Sum (n : ℕ) : ℕ := n/2 + n/3 + (if 4 ∣ n then n/4 else n/6)

def g (n : ℕ) : ℕ := if 4 ∣ n then 13 * (n / 12) else n

theorem top3Sum_eq_g_of_mul6 {n : ℕ} (h6 : 6 ∣ n) : top3Sum n = g n := by
  classical
  by_cases h4 : 4 ∣ n
  · have h12 : 12 ∣ n := by
      have : Nat.lcm 4 6 ∣ n := Nat.lcm_dvd h4 h6
      have hlcm : Nat.lcm 4 6 = 12 := by native_decide
      simpa [hlcm] using this
    rcases h12 with ⟨m, rfl⟩

    have hdiv2 : (12 * m) / 2 = 6 * m := by
      calc
        (12 * m) / 2 = (2 * (6 * m)) / 2 := by ring
        _ = 6 * m := by
          simpa using (Nat.mul_div_cancel_left (m := 6 * m) (n := 2) (by decide : 0 < (2:ℕ)))

    have hdiv3 : (12 * m) / 3 = 4 * m := by
      calc
        (12 * m) / 3 = (3 * (4 * m)) / 3 := by ring
        _ = 4 * m := by
          simpa using (Nat.mul_div_cancel_left (m := 4 * m) (n := 3) (by decide : 0 < (3:ℕ)))

    have hdiv4 : (12 * m) / 4 = 3 * m := by
      calc
        (12 * m) / 4 = (4 * (3 * m)) / 4 := by ring
        _ = 3 * m := by
          simpa using (Nat.mul_div_cancel_left (m := 3 * m) (n := 4) (by decide : 0 < (4:ℕ)))

    simp [top3Sum, g, h4, hdiv2, hdiv3, hdiv4]
    ring_nf

  · rcases h6 with ⟨m, rfl⟩

    have hdiv2 : (6 * m) / 2 = 3 * m := by
      calc
        (6 * m) / 2 = (2 * (3 * m)) / 2 := by ring
        _ = 3 * m := by
          simpa using (Nat.mul_div_cancel_left (m := 3 * m) (n := 2) (by decide : 0 < (2:ℕ)))

    have hdiv3 : (6 * m) / 3 = 2 * m := by
      calc
        (6 * m) / 3 = (3 * (2 * m)) / 3 := by ring
        _ = 2 * m := by
          simpa using (Nat.mul_div_cancel_left (m := 2 * m) (n := 3) (by decide : 0 < (3:ℕ)))

    simp [top3Sum, g, h4, hdiv2, hdiv3]
    ring_nf

end Math.DivisorSequence
