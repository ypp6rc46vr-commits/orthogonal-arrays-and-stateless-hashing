import Check119.LJ124Bits
namespace LJ124
open scoped ENNReal
open Finset
noncomputable section
variable {w V : ℕ}
abbrev Seq (w V : ℕ) := List (Fin (2^w-V)) × Fin V
def trail (w V : ℕ) (z : Seq w V) := path (uniformCode w V) z.1 z.2

theorem draw (le : V≤2^w) (hi : 2^w<2*V) :
    Stops (trail w V) ∧ (∑' z,mass (trail w V z))=1 ∧
    (∀ x : Fin V, (∑' z : Seq w V, if z.2=x then mass (trail w V z) else 0) = (V:ℝ≥0∞)⁻¹) ∧
    (∑' z,mass (trail w V z)*(trail w V z).length) ≤ 2*(w:ℝ≥0∞) := by
  let a := uniformCode w V
  let r := (1/2:ℝ≥0∞)^w
  have non : 0<V := by omega
  have s : once a (fun _ => 1) = V*r := by simp [once,a,uniformCode,mass,r,tsum_fintype]
  have q : reject a = ((2^w-V:ℕ):ℝ≥0∞)*r := by simp [reject,a,uniformCode,mass,r,tsum_fintype]
  have h : reject a + once a (fun _ => 1)=1 := by
    rw [q,s,← add_mul,← Nat.cast_add,Nat.sub_add_cancel le,Nat.cast_pow,Nat.cast_ofNat]
    unfold r
    rw [← mul_pow,ENNReal.mul_div_cancel (by norm_num) (by finiteness),one_pow]
  have b : 1-reject a=V*r := by
    have f : reject a≠⊤ := by rw [q];unfold r;finiteness
    conv_lhs => lhs;rw [← h]
    rw [ENNReal.add_sub_cancel_left f,s]
  have p : reject a<1 := tsub_pos_iff_lt.mp (by rw [b];apply pos_iff_ne_zero.mpr;unfold r;exact mul_ne_zero (by positivity) (pow_ne_zero _ (by simp)))
  refine ⟨terminal (interval le),terminates a h p,?_,?_⟩
  · intro x
    apply acceptedLabel a id x p
    rw [b,mul_right_comm,ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]
    simp [once,a,uniformCode,mass,r,tsum_fintype,mul_ite]
  · have j : (1-reject a)⁻¹ ≤ 2 := by
      have l : (1:ℝ≥0∞) ≤ 2*(1-reject a) := by
        rw [b,← mul_assoc]
        conv_lhs => rw [← h,q,s,← add_mul,← Nat.cast_add,Nat.sub_add_cancel le]
        exact mul_le_mul_right' (by exact_mod_cast hi.le) _
      have z := mul_le_mul_right' l (1-reject a)⁻¹
      rw [one_mul,mul_assoc,ENNReal.mul_inv_cancel (tsub_pos_of_lt p).ne' (by finiteness),mul_one] at z
      exact z
    have e := work a (fun z => (a z).length) h p
    have g : failed a (fun z => (a z).length) + once a (fun z => (a (.inr z)).length) = w := by
      conv_rhs => rw [← one_mul (w:ℝ≥0∞),← h,add_mul]
      simp [failed,once,reject,a,uniformCode,ENNReal.tsum_mul_right]
    simp_rw [fair,g] at e
    exact e.trans (mul_le_mul_right' j _)
end
end LJ124
