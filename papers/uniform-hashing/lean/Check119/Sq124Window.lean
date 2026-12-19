import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace Sq124
open Finset

def inside (n w z : ℕ) (J : ℤ) :=
  -((n:ℤ)+w)<(n:ℤ)*J-z*w ∧ (n:ℤ)*J-z*w<n+w

theorem width {n w z : ℕ} (p : 0<n) (I : Finset ℤ)
    (h : ∀ J ∈ I,inside n w z J) : n*I.card≤3*n+2*w := by
  rcases I.eq_empty_or_nonempty with e|s
  · simp [e]
  have a := h _ (I.min'_mem s)
  have b := h _ (I.max'_mem s)
  have le : I ⊆ Icc (I.min' s) (I.max' s) := fun _ hi =>
    mem_Icc.mpr ⟨I.min'_le _ hi,I.le_max' _ hi⟩
  have r : (I.card:ℤ) ≤ ((Icc (I.min' s) (I.max' s)).card:ℤ) := by exact_mod_cast card_le_card le
  rw [Int.card_Icc_of_le _ _ ((I.min'_le _ (I.max'_mem s)).trans (by omega))] at r
  have u := mul_le_mul_of_nonneg_left r (Int.natCast_nonneg n)
  have g : (n:ℤ)*I.card≤3*n+2*w := by linarith [a.1,b.2]
  exact_mod_cast g

def splitAt (Q n y : ℕ) := n*y/Q
theorem residual {Q : ℕ} (p : 0<Q) (n y y' : ℕ) :
    let d := (n:ℤ)*(y-y':ℤ)-Q*((splitAt Q n y:ℤ)-splitAt Q n y');
    -(Q:ℤ)<d ∧ d<Q := by
  have one (u : ℕ) : (Q:ℤ)*splitAt Q n u + (↑(n*u%Q:ℕ):ℤ)=n*(u:ℤ) := by
    unfold splitAt;exact_mod_cast (Nat.div_add_mod (n*u) Q)
  have x : (↑(n*y%Q:ℕ):ℤ)<Q := by exact_mod_cast Nat.mod_lt _ p
  have r : (↑(n*y'%Q:ℕ):ℤ)<Q := by exact_mod_cast Nat.mod_lt _ p
  dsimp only
  constructor <;> linarith [one y,one y',Int.natCast_nonneg (n*y%Q),Int.natCast_nonneg (n*y'%Q)]

theorem window {Q q n w z y y' : ℕ} (hQ : 0<Q) (hn : 0<n) (hw : 0<w)
    (hq : 0<q) (dv : q∣w)
    (hit : Nat.ModEq n (z+splitAt Q n y') (splitAt Q n y)) :
    ∃ J : ℤ,inside n w z J ∧ Nat.ModEq q ((J%q).toNat+splitAt Q w y') (splitAt Q w y) := by
  obtain ⟨l,eq⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hit)
  rw [Nat.cast_add] at eq
  let J : ℤ := (splitAt Q w y:ℤ)-splitAt Q w y'-l*w
  refine ⟨J,?_,?_⟩
  · have a := residual hQ n y y'
    have b := residual hQ w y y'
    have wp : 0<(w:ℤ) := by exact_mod_cast hw
    have np : 0<(n:ℤ) := by exact_mod_cast hn
    have qp : 0<(Q:ℤ) := by exact_mod_cast hQ
    unfold inside J
    constructor <;> apply lt_of_mul_lt_mul_left _ qp.le <;>
      linarith only [mul_lt_mul_of_pos_left a.1 wp,mul_lt_mul_of_pos_left a.2 wp,
        mul_lt_mul_of_pos_left b.1 np,mul_lt_mul_of_pos_left b.2 np,congrArg (fun r : ℤ => (Q:ℤ)*w*r) eq]
  rw [← Int.natCast_modEq_iff,Nat.cast_add,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  apply ((Int.mod_modEq J (q:ℤ)).add_right _).trans
  rw [Int.modEq_iff_dvd,show (splitAt Q w y:ℤ)-(J+splitAt Q w y')=l*w by unfold J;ring]
  exact dvd_mul_of_dvd_right (by exact_mod_cast dv) _
end Sq124
