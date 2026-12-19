import Check119.LJ124Retry
namespace LJ124
open scoped ENNReal
open Finset
noncomputable section
variable {F S : Type} (a : F ⊕ S → List Bool)

def bill (c : F ⊕ S → ℝ≥0∞) : List F → S → ℝ≥0∞
  | [],s => c (.inr s)
  | f::l,s => c (.inl f) + bill c l s

theorem fair (l : List F) (s : S) :
    bill (fun z => (a z).length) l s = (path a l s).length := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [bill,path,ih]

variable (c : F ⊕ S → ℝ≥0∞)
def ran (l : List F) := ∑' s : S,mass (path a l s) * bill c l s
def failed := ∑' f : F,mass (a (.inl f))*c (.inl f)

theorem extend (n : ℕ) :
    layer (ran a c) (n+1)=failed a c * layer (pay a (fun _ => 1)) n +
      reject a * layer (ran a c) n := by
  rw [nextLayer]
  unfold failed reject layer ran pay
  simp only [path,bill,append,mul_add,ENNReal.tsum_add,mul_one]
  congr 1
  · simp_rw [mul_right_comm (mass (a (.inl _))) (mass (path a _ _)) (c (.inl _)),mul_assoc,ENNReal.tsum_mul_left,← mul_assoc,ENNReal.tsum_mul_right]
  · simp_rw [mul_assoc,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

theorem work (h : reject a + once a (fun _ => 1) = 1) (p : reject a < 1) :
    ∑' z : List F × S,mass (path a z.1 z.2)*bill c z.1 z.2 ≤
      (1-reject a)⁻¹ * (failed a c + once a (fun s => c (.inr s))) := by
  let B := failed a c + once a (fun s => c (.inr s))
  let U := (1-reject a)⁻¹*B
  have recU : B+reject a*U=U := by
    have q : (1-reject a)*U=B := by
      unfold U
      rw [← mul_assoc,ENNReal.mul_inv_cancel (tsub_pos_of_lt p).ne' (by finiteness),one_mul]
    rw [← q,← add_mul,tsub_add_cancel_of_le p.le,one_mul]
  have norm : ∑' i,layer (pay a (fun _ => 1)) i = 1 := by
    rw [← total]
    have u := terminates a h p
    rw [ENNReal.tsum_prod (f:=fun l s => mass (path a l s))] at u
    simpa [pay] using u
  rw [ENNReal.tsum_prod (f:=fun l s => mass (path a l s)*bill c l s)]
  change (∑' l,ran a c l) ≤ U
  rw [total,ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',zero]
    simp_rw [extend,sum_add_distrib,← mul_sum]
    have b : (∑ i∈range n,layer (pay a (fun _ => 1)) i) ≤ 1 :=
      (ENNReal.sum_le_tsum _).trans_eq norm
    have t := add_le_add (mul_le_mul_left' b (failed a c)) (mul_le_mul_left' ih (reject a))
    rw [mul_one] at t
    apply le_trans (add_le_add_right t _)
    rw [add_right_comm]
    exact recU.le

theorem budget {B : ℝ≥0∞} (h : reject a + once a (fun _ => 1) = 1) (p : reject a < 1)
    (one : failed a c + once a (fun s => c (.inr s)) ≤ B) :
    ∑' z : List F × S,mass (path a z.1 z.2)*bill c z.1 z.2 ≤ (1-reject a)⁻¹*B :=
  (work a c h p).trans (mul_le_mul_left' one _)

theorem acceptedLabel {L : Type} [DecidableEq L] (out : S → L)
    (x : L) (p : reject a < 1) (r : ℝ≥0∞)
    (ok : once a (fun s => if out s=x then 1 else 0)=(1-reject a)*r) :
    ∑' z : List F × S, (if out z.2=x then mass (path a z.1 z.2) else 0) = r := by
  have u := retry a (fun s => if out s=x then 1 else 0)
  rw [ok,← mul_assoc,ENNReal.inv_mul_cancel (tsub_pos_of_lt p).ne' (by finiteness),one_mul] at u
  simpa [mul_ite] using u
end
end LJ124
