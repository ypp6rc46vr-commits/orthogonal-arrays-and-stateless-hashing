import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Jet125
open Finset Polynomial

theorem slices {ι : Type} [Fintype ι] [DecidableEq ι] (E : (ι → Fin 6) → ℤ)
    (zero : ∀ x i, ∑ a : Fin 6, E (Function.update x i a) = 0)
    (dense : ∀ x, (∀ i, x i ≠ 0) → E x = 0) (x : ι → Fin 6) : E x = 0 := by
  suffices ∀ S : Finset ι, ∀ y : ι → Fin 6, (∀ i, y i = 0 → i ∈ S) → E y = 0 from
    this univ x fun i _ => mem_univ i
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y h
    exact dense y fun i he => notMem_empty i (h i he)
  | @insert i S hi ih =>
    intro y h
    by_cases he : y i = 0
    · have hz := zero y i
      rw [←sum_erase_add _ _ (mem_univ (0:Fin 6))] at hz
      have rest : ∑ a ∈ univ.erase (0:Fin 6), E (Function.update y i a) = 0 := by
        apply sum_eq_zero
        intro a ha
        apply ih
        intro j hj
        by_cases ji : j = i
        · subst j
          rw [Function.update_self] at hj
          exact ((mem_erase.mp ha).1 hj).elim
        · rw [Function.update_of_ne ji] at hj
          exact (mem_insert.mp (h j hj)).resolve_left ji
      rw [rest,zero_add,←he,Function.update_eq_self] at hz
      exact hz
    · apply ih
      intro j hj
      exact (mem_insert.mp (h j hj)).resolve_left (by rintro rfl; exact he hj)

theorem hermite {ι K : Type} [Fintype ι] [Field K] (x : ι → K)
    (inj : Function.Injective x) (s : ι → ℕ) (f : K[X])
    (hd : f.natDegree < ∑ i,s i)
    (same : ∀ i, (X-C (x i))^(s i) ∣ f) : f=0 := by
  by_contra hn
  have dvd : ∏ i,(X-C (x i))^(s i) ∣ f :=
    Fintype.prod_dvd_of_coprime (fun _ _ he => (pairwise_coprime_X_sub_C inj he).pow) same
  have h := natDegree_le_of_dvd dvd hn
  rw [natDegree_prod univ (fun i => (X-C (x i))^(s i)) (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero (x i)))] at h
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at h
  exact (not_le_of_gt hd) h

theorem oneHeavy (t r s : ℕ) (ht : 3≤t) (hr : t-1≤r) (hs : 0<s)
    (budget : r+s≤t) : s=1 ∧ r=t-1 := by omega

theorem share (heavy light : Fin 6 → ℝ) (a : ℝ) (fixed : ∀ e, heavy e=a) :
    (∑ e, heavy e*light e)/6 = a*((∑ e,light e)/6) := by
  simp_rw [fixed]
  rw [←mul_sum];ring

theorem mixture (q k t : ℕ) (n repair : ℤ)
    (deficit : repair = 6*(k:ℤ) - (6:ℤ)^t*n) :
    (6:ℤ)^t*n+repair+6*(q-1:ℤ)*k = 6*(q:ℤ)*k := by rw [deficit];ring

theorem budget (M S t a : ℕ) (ha : a<t) (h : 2*t*M≤S) :
    S ≤ 2*(S-a*M) ∧ a*M+(S-a*M)=S := by
  have h' := Nat.mul_le_mul_right M ha.le
  rw [mul_assoc] at h
  omega

theorem lastBound (q : ℕ) (h : 7≤q) : 5*(q-1)≤6*(q-2) := by omega

theorem avoid (t T B q : ℕ) (h : (T+1)*B≤6*(q-1)) (hB : 6^t ∣ B)
    (hq : 6^t ∣ q-1) : B ≤ 6*(q-1)-T*B ∧ 6^t ∣ 6*(q-1)-T*B := by
  rw [add_mul,one_mul] at h
  exact ⟨by omega,Nat.dvd_sub (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hB _)⟩
end Jet125
