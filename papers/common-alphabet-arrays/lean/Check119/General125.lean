import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Ring.GeomSum

namespace General125
open Finset

def coin (z t : ℕ) : ℕ := (1+z) * ∑ i ∈ range t, (z^2)^i

theorem factor {z : ℕ} (hz : 1 < z) (t : ℕ) :
    coin z t * (z-1) = z^(2*t)-1 := by
  have k : (1+z)*(z-1) = z^2-1 := by
    simpa [sum_range_succ] using geom_sum_mul_of_one_le hz.le 2
  rw [coin, mul_comm (1+z), mul_assoc, k, geom_sum_mul_of_one_le (Nat.one_le_pow _ _ hz.le), pow_mul]

theorem valuation {p z t : ℕ} [hp : Fact p.Prime] (hz : 1 < z)
    (ht : 0 < t) (h : p ∣ z-1) (h4 : p=2 → 4 ∣ z-1) :
    padicValNat p (coin z t) = padicValNat p (2*t) := by
  have hne : ¬p ∣ z := by
    intro hd
    have e := Nat.dvd_sub hd h
    rw [show z - (z-1) = 1 by omega] at e
    exact hp.out.not_dvd_one e
  have ne : coin z t ≠ 0 := by
    intro e
    have hgt := Nat.one_lt_pow (show 2*t ≠ 0 by omega) hz
    have f := factor hz t
    rw [e,zero_mul] at f
    omega
  have e := padicValNat.mul (p:=p) ne (show z-1 ≠ 0 by omega)
  rw [factor hz] at e
  obtain eq|odd := hp.out.eq_two_or_odd
  · subst p
    have hdiv := h4 rfl
    have val : padicValNat 2 (z+1) = 1 := by
      have k : z+1 = 2*((z+1)/2) := by omega
      rw [k, padicValNat.mul (by decide) (by omega),padicValNat.self (by decide),
        padicValNat.eq_zero_of_not_dvd (by omega),add_zero]
    have l := padicValNat.pow_two_sub_pow hz h hne (show 2*t ≠ 0 by omega) (even_two_mul t)
    rw [one_pow,val,e] at l
    omega
  · have l := padicValNat.pow_sub_pow (Nat.odd_iff.mpr odd) hz h hne (show 2*t ≠ 0 by omega)
    rw [one_pow,e] at l
    omega

end General125
