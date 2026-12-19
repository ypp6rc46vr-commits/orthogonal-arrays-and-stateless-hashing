import Check119.LinearPrefix
import Mathlib.RingTheory.RootsOfUnity.Complex
namespace CloseDual119
open Finset Function
variable {n : ℕ} [NeZero n] {ι Z : Type} [Fintype ι] [Fintype Z] [AddCommGroup Z]

noncomputable def root (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)
noncomputable def chi (x : ZMod n) : ℂ := root n ^ x.val

theorem faithful {x : ZMod n} : chi x = 1 ↔ x = 0 := by
  rw [chi,root,(Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one_iff_dvd]
  exact (Nat.dvd_iff_mod_eq_zero.trans (by rw [Nat.mod_eq_of_lt x.val_lt,ZMod.val_eq_zero]))

theorem split (x y : ZMod n) : chi (x+y) = chi x * chi y := by
  have e : root n ^ n = 1 := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one
  unfold chi
  rw [ZMod.val_add,← pow_add]
  generalize x.val+y.val = k
  conv => rhs; rw [← Nat.mod_add_div k n,pow_add,pow_mul,e,one_pow,mul_one]

theorem cancel (f : Z → ZMod n) (add : ∀ x y, f (x+y) = f x + f y)
    (non : ∃ d, f d ≠ 0) : ∑ z, chi (f z) = 0 := by
  obtain ⟨d,hd⟩ := non
  have e : (∑ z, chi (f z)) * chi (f d) = ∑ z, chi (f z) := by
    rw [sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight d) _ _ (fun z => by simp only [Equiv.coe_addRight,add,split])
  exact (mul_eq_zero.mp (show (∑ z, chi (f z)) * (chi (f d)-1) = 0 by rw [mul_sub,mul_one,e,sub_self])).resolve_right
    (sub_ne_zero.mpr (mt faithful.mp hd))

def dot (v x : ι → ZMod n) := ∑ i, v i * x i

theorem orthogonal [DecidableEq ι] (x : ι → ZMod n) (h : x ≠ 0) :
    ∑ v, chi (dot v x) = 0 := by
  classical
  apply cancel
  · intro a b
    simp [dot,add_mul,sum_add_distrib]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact ⟨fun j => if j=i then 1 else 0, by simpa [dot,ite_mul] using hi⟩

theorem onto (L : Z →+ (ι → ZMod n))
    (trivial : ∀ v, (∀ z, dot v (L z) = 0) → v = 0) : Surjective L := by
  classical
  intro x
  by_contra! bad
  have h : (∑ z, ∑ v, chi (dot v (L z - x))) = 0 :=
    sum_eq_zero (fun z _ => orthogonal _ (sub_ne_zero.mpr (bad z)))
  rw [sum_comm,sum_eq_single (0 : ι → ZMod n)] at h
  · have e : chi (0 : ZMod n) = 1 := faithful.mpr rfl
    simp [dot,e,Fintype.card_ne_zero] at h
  · intro v _ hv
    have e : ∑ z, chi (dot v (L z)) = 0 := by
      apply cancel
      · intro a b
        simp [dot,mul_add,sum_add_distrib]
      exact not_forall.mp (mt (trivial v) hv)
    have id (z : Z) : dot v (L z - x) = dot v (L z) + dot v (-x) := by
      simp [dot,sub_eq_add_neg,mul_add,sum_add_distrib]
    simp_rw [id,split,← sum_mul,e,zero_mul]
  · simp
end CloseDual119
#print axioms CloseDual119.faithful
#print axioms CloseDual119.split
#print axioms CloseDual119.cancel
#print axioms CloseDual119.orthogonal
#print axioms CloseDual119.onto
