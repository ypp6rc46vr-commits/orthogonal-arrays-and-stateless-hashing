import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Overlap124
open Finset

theorem drop {I : Type} [DecidableEq I] (A S : Finset I) (a D b : ℕ)
    (h : a+D < (S∩A).card) (prod : b ≤ (S \ A).card+a+D) : b<S.card := by
  have := card_sdiff_add_card_inter S A
  omega

theorem odd (l n : ℕ) (hl : 32≤l) (good : l≤16*n) :
    ∃ k : ℕ, k≤n ∧ k%2=1 ∧ l≤32*k := by
  by_cases h : n%2=1
  · exact ⟨n,by omega⟩
  · exact ⟨n-1,by omega⟩

theorem gap (l k D u : ℝ) (hd : 0<D) (hk : l≤32*k) (hu : 0≤u)
    (size : 256*D≤l*u) : D < k*u/4 := by
  linarith [mul_le_mul_of_nonneg_right hk hu]

theorem ratio (e : ℝ) (h : 3/32 ≤ e) : 1/512 ≤ 2*(e-1/16)^2 := by
  nlinarith [sq_nonneg (e-3/32)]

theorem widths (l b g m r w : ℕ) (budget : 2*l*m*g≤w)
    (power : 2^(l-1)≤l*m) (hb : b≤m) (outputs : r=g*2^(l-1)) :
    g*l*b+g*l*m≤w ∧ g*l*b+r-1≤w := by
  have h := Nat.mul_le_mul_left (g*l) hb
  have q := Nat.mul_le_mul_left g power
  rw [←mul_assoc] at q
  rw [outputs]
  constructor
  · linarith
  · have e : g*l*b+g*2^(l-1) ≤ w := by linarith
    omega

theorem change (p u c a : ℝ) (pa : 0 ≤ a) (lo : a/2 ≤ p)
    (cauchy : p^2 ≤ u*c) : a^2 ≤ 4*u*c := by nlinarith

end Overlap124
