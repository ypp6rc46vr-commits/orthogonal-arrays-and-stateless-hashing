import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Label124
open Finset
-- Raw counts on the F arm include every possible base seed, even if B=0.
theorem joint (H G a e B : ℤ) :
    G*e*H+G*a*H*B=G*H*(e+a*B) := by ring

theorem dropped :
    (64741*256*((2^32-1)*256+2^32) : ℕ) % (2^32) = 795*65536 := by
  norm_num

-- Appending the last block bijects the lists contributing the opposing terms.
theorem cancel {α β : Type} [Fintype α] [Fintype β]
    (append : α ≃ β) (u : α → ℤ) (v : β → ℤ)
    (h : ∀ i, u i = -v (append i)) (empty single : ℤ) (hs : empty = -single) :
    empty + (∑ i, u i) + single + (∑ j, v j) = 0 := by
  rw [show u = fun i => -v (append i) by funext i; exact h i,
    sum_neg_distrib,Equiv.sum_comp append v,hs];ring

-- Reuse, conditionally on the high part and all other tapes.
theorem reuse {α : Type} [Fintype α] (left : Bool) (f g : α → ℤ) :
    (∑ i, ∑ j, if left then f i else g j) =
    Fintype.card α * (∑ z, if left then f z else g z) := by
  cases left <;> simp [Finset.mul_sum]

-- OBS: scaled sizes match original four arm counts.
theorem obs (b e a H G : ℕ) (h : e ≤ b) (D : ℕ) (k : b+a*H ≤ D) :
    G*e + G*(b-e) = G*b ∧
    G*(a*H) + G*(D-(b+a*H)) = G*D-G*b := by
  rw [← mul_add,← mul_add, Nat.add_sub_of_le h, ← Nat.mul_sub]
  constructor
  · rfl
  · congr 1;omega

-- fixed high coefficients and v label outputs, uniform fiber of the K masks
theorem masks {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (eval : α ≃ β × γ) (y : β) [DecidableEq β] :
    (∑ x, if (eval x).1=y then (1:ℕ) else 0) = Fintype.card γ := by
  rw [Equiv.sum_comp eval (fun z => if z.1=y then (1:ℕ) else 0)]
  rw [Fintype.sum_prod_type, Finset.sum_comm];simp

theorem mixed {α : Type} (good : Finset α) (count : α → ℕ) (L K w u v : ℕ)
    (hu : w*u ≤ L) (hv : v ≤ K) (a : good.card=2^(L-w*u))
    (b : ∀ i ∈ good, count i = 2^(w*(K-v))) :
    ∑ i ∈ good, count i = 2^(L+K*w-w*(u+v)) := by
  rw [sum_congr rfl b, sum_const, nsmul_eq_mul,a, Nat.cast_id, ←pow_add]
  congr 1
  rw [Nat.mul_sub, mul_add, mul_comm K w]
  have := Nat.mul_le_mul_left w hv
  omega

theorem retained (q N r s hits H total : ℕ)
    (a : 1024*N*r ≤ q) (b : q*s ≤ 128*hits)
    (c : q*s ≤ H+2*N*r*s) (d : hits+2*H ≤ total+2*(q*s)) :
    q*s ≤ 256*total := by
  linarith [Nat.mul_le_mul_right s a]

end Label124
