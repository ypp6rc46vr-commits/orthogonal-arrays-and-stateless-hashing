import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
namespace TreeV125
open Finset

-- Integer weighted moment table, one binary branch appended to each history.
theorem dp {I : Type} [Fintype I] (Z c : Bool → ℤ) (s w : I → ℤ) (k : ℕ) :
    (∑ i,∑ a,w i*c a*(s i+Z a)^k) =
      ∑ u∈range (k+1),(k.choose u:ℤ)*(∑ i,w i*s i^(k-u))*(∑ a,c a*Z a^u) := by
  have one (i : I) (a : Bool) : w i*c a*(s i+Z a)^k =
      ∑ u∈range (k+1),(k.choose u:ℤ)*(w i*s i^(k-u))*(c a*Z a^u) := by
    rw [add_comm (s i),add_pow,mul_sum]
    apply sum_congr rfl
    intro u _
    ring
  simp_rw [one]
  rw [sum_comm]
  simp_rw [show ∀ a : Bool,
      (∑ i,∑ u∈range (k+1),(k.choose u:ℤ)*(w i*s i^(k-u))*(c a*Z a^u)) =
      ∑ u∈range (k+1),∑ i,(k.choose u:ℤ)*(w i*s i^(k-u))*(c a*Z a^u) from
      fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  simp_rw [← sum_mul,← mul_sum]

theorem bitfactor (k u Q : ℕ) (b : k≤2*Q) : k.choose u≤2^(2*Q) := by
  apply le_trans (Nat.choose_le_two_pow k u)
  exact Nat.pow_le_pow_right (by decide) b

theorem precompute : (2:ℕ).choose 1 > (1:ℕ)*(1+0)^2 := by decide
end TreeV125
