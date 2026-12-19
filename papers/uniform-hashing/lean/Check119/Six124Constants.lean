import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace Six124
variable {m t q s D : ℝ}

theorem ratio {C : ℝ} (hm : 1≤m) (ht : 0≤t) (hs : s^2=q)
    (hq : q≤70*m) (hc : 0<C) (sm : (C*t)^2≤m) :
    C*t≤m ∧ C*t*s≤(42/5)*m := by
  have h : (C*t*s)^2≤m*(70*m) := by
    rw [mul_pow]
    exact mul_le_mul sm (hs.le.trans hq) (sq_nonneg _) (by linarith)
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (C*t*s-42/5*m)]

theorem original (hm : 1≤m) (ht : 0≤t) (hs : s^2=q) (hq : q≤70*m)
    (sm : (1000000*t)^2≤m)
    (b : |D-1/6| * m≤74*t+q/16807+2160*t*s) : |D-1/6|<23/1000 := by
  have u := ratio hm ht hs hq (by norm_num) sm
  apply lt_of_mul_lt_mul_right _ (show 0≤m by linarith)
  linarith

theorem enhanced (hm : 1≤m) (ht : 0≤t) (hs : s^2=q) (hq : q≤70*m)
    (sm : (100000*t)^2≤m)
    (b : |D-1/6| * m≤74*t+q/4802+600*t*s) : |D-1/6|<66/1000 ∧ D<1/4 := by
  have u := ratio hm ht hs hq (by norm_num) sm
  have r : |D-1/6|<66/1000 := by
    apply lt_of_mul_lt_mul_right _ (show 0≤m by linarith)
    linarith
  exact ⟨r,by linarith [(abs_lt.mp r).2]⟩

theorem paired {X Y : Type} (f : X → Y) (diff : X → X → ℝ)
    (diag : ∀ x y, f x=f y → diff x y=1)
    (lo : ∀ x y,x≠y → diff x y<1/4) : Function.Injective f := by
  intro x y e
  by_contra h
  linarith [diag x y e,lo x y h]
end Six124
