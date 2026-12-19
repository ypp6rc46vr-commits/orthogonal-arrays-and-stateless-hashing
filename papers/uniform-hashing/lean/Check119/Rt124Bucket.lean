import Check119.Rt124Rows
import Mathlib.Tactic.IntervalCases
namespace Rt124
open Finset
variable {K : Type} [Field K] [Fintype K] {q A p m : ℕ}

theorem blocks (y d : ℕ) (hy : y<6) :
    (∑ i ∈ range (6*d), if i%6=y then (1:ℚ) else 0)=d := by
  induction d with
  | zero => simp
  | succ d h =>
    rw [mul_add,mul_one,sum_range_add,h]
    simp only [Nat.mul_mod_right,Nat.add_mod (6*d),zero_add,Nat.mod_mod]
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
    interval_cases y <;> norm_num [sum_range_succ] <;> ring

theorem buckets (ι : Fin q ≃ K) (size : q%6=1) (eq : A=q+5) :
    Single124.Bucket (fun v => (ι.symm v).val%6) A := by
  intro y hy
  have h := blocks y (A/6) hy
  rw [show 6*(A/6)=q+5 by omega,sum_range_add] at h
  have r : (∑ v : K, if (ι.symm v).val%6=y then (1:ℚ) else 0) =
      (∑ i ∈ range q,if i%6=y then (1:ℚ) else 0) := by
    rw [← Equiv.sum_comp ι,← Fin.sum_univ_eq_sum_range (fun i => if i%6=y then (1:ℚ) else 0)]
    simp
  rw [r]
  have h' : (A:ℚ)=6*(↑(A/6):ℚ) := by exact_mod_cast (show A=6*(A/6) by omega)
  rw [show (A:ℚ)/6=↑(A/6) by linarith,← h]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [Nat.add_mod,size,Nat.mod_eq_of_lt (show i<6 by omega),Nat.mod_eq_of_lt (show 1+i<6 by omega)]

theorem embedding [ExpChar K p] (I : Fin q ↪ K) [NeZero q] (zero : I 0=0)
    (b : m<q) (x : ℕ → K) (spec : ∀ i ∈ range m, x i=I ⟨(i+1)%q,Nat.mod_lt _ (NeZero.pos q)⟩)
    (e : ℕ) (he : e=1 ∨ e=p) :
    (∀ i ∈ range m,x i≠0) ∧ Set.InjOn (fun i => x i^e) (range m) := by
  constructor
  · intro i hi a
    rw [spec i hi,← zero] at a
    have h := congrArg Fin.val (I.injective a)
    have := mem_range.mp hi
    simp [Nat.mod_eq_of_lt (show i+1<q by omega)] at h
  intro i hi j hj a
  have r : x i=x j := by
    rcases he with rfl|rfl
    · simpa using a
    exact frobenius_inj K e a
  rw [spec i hi,spec j hj] at r
  have h := congrArg Fin.val (I.injective r)
  have := mem_range.mp hi
  have := mem_range.mp hj
  simpa [Nat.mod_eq_of_lt (show i+1<q by omega),Nat.mod_eq_of_lt (show j+1<q by omega)] using h
end Rt124
