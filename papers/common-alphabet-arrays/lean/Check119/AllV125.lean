import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace AllV125
open Finset

theorem admissible (n μ q δ W J b s R : ℤ)
    (w : n*μ-δ*(q-1)=2*n*W) (a : b=n*μ-n*J-δ*q)
    (c : s=n*J-δ) (e : R∣W-J) :
    R∣b-s ∧ b+δ*q+(s+δ)=n*μ ∧ n∣s+δ := by
  have h : b-s=2*n*(W-J) := by rw [a,c];linarith
  exact ⟨h.symm ▸ dvd_mul_of_dvd_right e (2*n),by linarith,⟨J,by linarith⟩⟩

theorem gt (n μ A δ s T : ℤ) (t : T+A+s=n*μ) (h : n∣s+δ) (a : n∣A-2*δ)
    (p : 2∣n*μ-A) : n∣T-s ∧ 2∣T-s := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := a
  obtain ⟨u,hu⟩ := p
  exact ⟨⟨μ-w-2*v,by linarith⟩,⟨u-s,by linarith⟩⟩

theorem binary (μ s T : ℤ) (h : 2∣μ-s) (t : T+s=2*μ) : 4∣T-s := by omega

theorem five (P : ℕ) (h : 16≤P) (q : ℕ) (e : 16*P≤q) :
    5*(3*(P+1)) < q := by omega

theorem balance {n : ℕ} (c d : Fin n) (q : Fin n → ℚ) :
    ∑ i,(q i+(if c=i then 1 else 0)+(if d=i then 1 else 0)) =
      (∑ i,q i)+2 := by simp [sum_add_distrib];ring

theorem binaryBalance (pp pm mp mm h : ℤ)
    (total : pp+pm+mp+mm=h) (a : pp+pm=mp+mm) (b : pp+mp=pm+mm)
    (dot : pp+mm=pm+mp) :
    4*pp=h ∧ 4*pm=h ∧ 4*mp=h ∧ 4*mm=h := by omega

theorem falling (K Q j : ℕ) (h : K≤Q) (x : j≤K) (y : j<Q) :
    ((K-j:ℕ):ℚ)/((Q-j:ℕ):ℚ)≤(K:ℚ)/Q := by
  have a : 0<Q := by omega
  have b : 0<Q-j := by omega
  field_simp
  rw [Nat.cast_sub x,Nat.cast_sub y.le]
  nlinarith [mul_le_mul_of_nonneg_right (show (K:ℚ)≤Q by exact_mod_cast h) (Nat.cast_nonneg (α:=ℚ) j)]
end AllV125
