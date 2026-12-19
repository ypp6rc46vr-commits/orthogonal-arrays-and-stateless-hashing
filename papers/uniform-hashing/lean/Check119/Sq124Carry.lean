import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
namespace Sq124
open Finset
variable {K : Type} [Field K] {p e : ℕ}

def carry (p r y i : ℕ) : Fin 2 :=
  if p^i ≤ r%p^i + y%p^i then 1 else 0

theorem carryZero (p r y : ℕ) : carry p r y 0=0 := by simp [carry];omega

theorem quotient (hp : 0<p) (r y i : ℕ) :
    (r+y)/p^i=r/p^i+y/p^i+(carry p r y i).val := by
  rw [Nat.add_div (pow_pos hp i),carry]
  split <;> rfl

def digit (p i y : ℕ) := y/p^i%p
def rho (p e : ℕ) (E : ℕ → K) (y : ℕ) := ∑ i ∈ range e, (digit p i y:K)*E i
abbrev Signs (e : ℕ) := Fin (e-1) → Fin 2
def shifts (e : ℕ) (E : ℕ → K) (w : Signs e) :=
  ∑ i ∈ range e, (if h : 0<i ∧ i<e then ((w ⟨i-1,by omega⟩).val:K) else 0)*E i

theorem reduce (K : Type) [Field K] (p : ℕ) [CharP K p] (a : ℕ) :
    ((a%p:ℕ):K)=a := by
  have h := congrArg (Nat.cast : ℕ → K) (Nat.mod_add_div a p)
  simpa only [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K p,zero_mul,add_zero] using h

theorem column [CharP K p] (hp : 0<p) {r a y i : ℕ} (hi : i<e)
    (h : Nat.ModEq (p^e) (r+y) a) :
    (digit p i a:K)=(digit p i r:K)+digit p i y+(carry p r y i).val := by
  have d := h.of_dvd (show p^i*p ∣ p^e by rw [← pow_succ];exact pow_dvd_pow _ hi)
  have u : digit p i a=digit p i (r+y) := by
    unfold digit
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (r+y)]
    exact congrArg (· /p^i) d.symm
  rw [u]
  unfold digit
  simp only [reduce K p,quotient hp,Nat.cast_add]

theorem borrow [CharP K p] (hp : 0<p) (E : ℕ → K) {r a y : ℕ}
    (h : Nat.ModEq (p^e) (r+y) a) :
    ∃ w : Signs e,rho p e E a-rho p e E y=rho p e E r+shifts e E w := by
  refine ⟨fun j => carry p r y (j.val+1),?_⟩
  unfold rho shifts
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have u := mem_range.mp hi
  rw [column hp u h]
  by_cases b : 0<i
  · rw [dif_pos ⟨b,u⟩]
    simp only [Nat.sub_add_cancel b]
    ring
  obtain rfl : i=0 := by omega
  simp [carryZero]
  <;> ring

theorem countSigns (e : ℕ) : Fintype.card (Signs e)=2^(e-1) := by simp [Signs]
end Sq124
