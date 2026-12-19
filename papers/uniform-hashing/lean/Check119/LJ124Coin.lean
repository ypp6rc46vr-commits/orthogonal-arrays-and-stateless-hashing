import Check119.LJ124Draw
import Check119.LinearCoins
namespace LJ124
open LinearCoin119 Finset
open scoped ENNReal
noncomputable section
variable {V w N : ℕ}

def below (w V c : ℕ) :=
  ∑' z : Seq w V, if z.2.val<c then mass (trail w V z) else 0

theorem under (le : V≤2^w) (hi : 2^w<2*V) {c : ℕ} (h : c≤V) :
    below w V c = (c:ℝ≥0∞) * (V:ℝ≥0∞)⁻¹ := by
  induction c with
  | zero => simp [below]
  | succ c ih =>
    have eq (z : Seq w V) : (if z.2.val<c+1 then mass (trail w V z) else 0)=
        (if z.2.val<c then mass (trail w V z) else 0) +
        (if z.2=⟨c,h⟩ then mass (trail w V z) else 0) := by
      by_cases e : z.2.val<c
      · rw [if_pos (by omega),if_pos e,if_neg (by intro f;rw [f] at e;exact (lt_irrefl c) e),add_zero]
      rw [if_neg e,zero_add]
      by_cases f : z.2.val=c
      · rw [if_pos (by omega),if_pos (Fin.ext f)]
      rw [if_neg (by omega),if_neg (fun g => f (congrArg Fin.val g))]
    unfold below at ih ⊢
    simp_rw [eq,ENNReal.tsum_add,ih (by omega),(draw le hi).2.2.1,Nat.cast_succ,add_mul,one_mul]

theorem conditional (le : V≤2^w) (hi : 2^w<2*V) (ok : N≤V) (a : ℕ) :
    (∑ x ∈ range (2^a), mass (bits a x) * below w V (rest V (2^a*N) x)) =
      (N:ℝ≥0∞)/(V:ℝ≥0∞) := by
  have e (x : ℕ) := under le hi (c:=rest V (2^a*N) x) (min_le_left _ _)
  simp_rw [e,mass,length,← Finset.mul_sum,← Finset.sum_mul,← Nat.cast_sum,telescope,
    Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left _ ok),Nat.sub_zero,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_assoc,← mul_assoc,← mul_pow,ENNReal.div_mul_cancel (by norm_num) (by finiteness),
      one_pow,one_mul,div_eq_mul_inv]
end
end LJ124
