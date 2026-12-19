import Mathlib.Algebra.Polynomial.Roots
import Check119.Single124Projection
import Mathlib.Tactic.IntervalCases
namespace Single124
open Finset Polynomial
variable {K : Type} [Field K] [Fintype K] {q A d : ℕ}

theorem equal (ι : Fin q ≃ K) (ell : K → ℕ) (size : q=6*d+1) (pos : 0<d)
    (low : ∀ x,ell x<6) (power : ∀ x : K,x≠0 → (3:K)^ell x=x^d)
    [DecidableEq K] (y : ℕ) (hy : y<6) :
    (((univ : Finset K).erase 0).filter (fun x => ell x=y)).card=d := by
  let U := (univ : Finset K).erase 0
  let n (c : ℕ) := (U.filter (fun x => ell x=c)).card
  have card : U.card=6*d := by
    rw [show U=univ.erase (0:K) from rfl,card_erase_of_mem (mem_univ _),card_univ,
      ← Fintype.card_congr ι,Fintype.card_fin,size,Nat.add_sub_cancel]
  have le (c : ℕ) : n c≤d := by
    have sub : U.filter (fun x => ell x=c) ⊆ (nthRoots d ((3:K)^c)).toFinset := by
      intro x hx
      obtain ⟨h,e⟩ := mem_filter.mp hx
      apply Multiset.mem_toFinset.mpr
      rw [mem_nthRoots pos,← power x (mem_erase.mp h).1,e]
    exact (card_le_card sub).trans ((Multiset.toFinset_card_le (m:=nthRoots d ((3:K)^c))).trans (card_nthRoots _ _))
  have r : U.card=∑ c ∈ range 6,n c :=
    card_eq_sum_card_fiberwise (f:=ell) (fun x _ => mem_range.mpr (low x))
  change n y=d
  by_contra ne
  have h := sum_lt_sum (s:=range 6) (f:=n) (g:=fun _ => d) (fun c _ => le c)
    ⟨y,mem_range.mpr hy,lt_of_le_of_ne (le y) ne⟩
  rw [← r,card,sum_const,card_range,smul_eq_mul] at h
  omega

theorem buckets (ι : Fin q ≃ K) (ell : K → ℕ) (size : q=6*d+1) (eq : A=q+5)
    (pos : 0<d) (low : ∀ x,ell x<6) (zero : ell 0=0)
    (power : ∀ x : K,x≠0 → (3:K)^ell x=x^d) : Bucket ell A := by
  classical
  intro y hy
  have e := equal ι ell size pos low power y hy
  have total : (A:ℚ)=6*d+6 := by exact_mod_cast (show A=6*d+6 by omega)
  rw [← add_sum_erase _ _ (mem_univ (0:K)),zero,← sum_filter,sum_const,e,nsmul_eq_mul]
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  interval_cases y <;> norm_num [sum_range_succ] <;> linarith
end Single124
