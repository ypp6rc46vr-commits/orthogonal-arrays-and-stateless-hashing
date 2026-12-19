import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace TreeV125
open Finset
open scoped Classical

theorem leaf (D : ℕ) (d : 5≤D) : 5*(D+1)≤6*D ∧ 5*D<5*(D+1) := by omega

theorem cycle (a b c x y z : ℚ) (tot : a+b+c=0) :
    let s := a+x
    let t := b+y
    let u := c+z
    let v := a-x
    let w := b-y
    let q := c-z
    (s^2+t^2+u^2+v^2+w^2+q^2)/2-(s*t+t*u+u*v+v*w+w*q+q*s) =
       2*(a^2+b^2+c^2)+(x-y+z)^2 := by
  dsimp
  rw [show c= -a-b by linarith]
  ring

theorem success (y M d : ℚ) (pos : 0<M) (dd : 0≤d) :
    let P := (y-y^2/M-d)/M
    P≤1/4 ∧ (¬(d≤y ∧ y≤M) → P≤0) := by
  dsimp
  constructor
  · field_simp; nlinarith [sq_nonneg (M-2*y)]
  intro h
  apply div_nonpos_of_nonpos_of_nonneg _ pos.le
  by_cases a : d≤y
  · have b : M<y := lt_of_not_ge (fun b => h ⟨a,b⟩)
    have u : y≤y^2/M := (le_div_iff₀ pos).mpr (by nlinarith)
    linarith
  linarith [div_nonneg (sq_nonneg y) pos.le]

theorem slot (R X v η δ : ℚ) (h : δ*R≤X^2) (u : η*v≤1) (s : 0≤η) :
    R-2*η*X^2+η^2*X^2*v ≤ (1-η*δ)*R := by
  nlinarith [mul_le_mul_of_nonneg_left h s,
    mul_le_mul_of_nonneg_left u (mul_nonneg s (sq_nonneg X))]

-- The one ordinary source belongs to this receiving label only.
theorem group {I : Type} (S : Finset I) (U : ℕ) (m : S.card≤U)
    (q : I → ℚ) (L : ℚ) (p : 0≤L) (e : ∀ i∈S,|q i|≤L) :
    |∑ i∈S,q i|≤U*L := by
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum e).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast m) p

theorem inlet {B : Type} [Fintype B] (c : B → ℚ) (R L u z : ℚ)
    (each : ∀ i, |c i|≤R*L) (one : |z|≤u*L)
    (safe : (Fintype.card B*R+u)*L<1/2) :
    |(∑ i,c i)+z|<1/2 := by
  apply lt_of_le_of_lt (abs_add_le ..)
  have e := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=univ) fun i _ => each i)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  rw [add_mul,mul_assoc] at safe
  exact lt_of_le_of_lt (add_le_add e one) safe

theorem rollback (Y R b corr : ℚ) (a : |Y|≤4*R*b) (c : |corr|≤4*R*b) :
    |Y+corr|≤8*R*b := by linarith [abs_add_le Y corr]
end TreeV125
