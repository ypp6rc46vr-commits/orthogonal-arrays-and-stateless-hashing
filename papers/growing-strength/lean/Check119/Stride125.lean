import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Stride125
open Finset
theorem step (s k K d : ℝ) (h : 2*K=k*(k+1)) :
    2*s+k*(k-1)/2-k^2-(2*s-K+d) = -d := by linarith
theorem density (M d B P R : ℝ) (p : 0 < M) (n : 0 < d) (H : 2*B ≤ P)
    (D : d ≤ P) (size : M ≤ R*d)
    (cover : 2*R*P-(2*R-1)*B ≤ M) (pos : 0 ≤ B) : False := by
  have a : 0 < R := by by_contra! f; nlinarith
  have r := mul_le_mul_of_nonneg_left D a.le
  by_cases b : 0 < B
  · nlinarith [mul_le_mul_of_nonneg_left H a.le]
  nlinarith
theorem scale (x G t : ℝ) (hp : 0 < t) (pg : 0 < G)
    (X : x ≤ 1.004*(t+1)*G) :
    0.48*x < 0.488*(t+1)*G := by nlinarith

-- C counts ordered pairs with prescribed overlap. The row labels can repeat.
theorem diagonal {I : Type} [Fintype I] [DecidableEq I] (w : I → I → ℝ)
    (d v : ℝ) (C : I → Finset I) (away : ∀ i, i ∉ C i)
    (diag : ∀ i, w i i = d) (pair : ∀ i j, j ∈ C i → w i j = d-2*v)
    (energy : ∀ i, ∑ j, (w i j)^2 = Fintype.card I * d) :
    (Fintype.card I : ℝ)*d^2 + (∑ i, ((C i).card:ℝ))*(d-2*v)^2 ≤
      (Fintype.card I : ℝ)^2*d := by
  have a (i : I) : d^2 + (C i).card * (d-2*v)^2 ≤ Fintype.card I * d := by
    rw [←energy i]
    have e : ∑ j ∈ C i, (w i j)^2 = (C i).card * (d-2*v)^2 := by
      rw [←nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun j h => by rw [pair i j h])
    rw [←e]
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (C i)))
      (f:=fun j => (w i j)^2) (fun _ _ _ => sq_nonneg _)
    rwa [sum_insert (away i),diag] at h
  have e := sum_le_sum (s:=univ) (fun i _ => a i)
  rw [sum_add_distrib,←sum_mul,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at e
  nlinarith
end Stride125
