import Check119.Sq124Window
import Check119.Sq124Scan
namespace Sq124
open Finset
variable {Q n b c : ℕ}

def color (n b i : ℕ) := ((i+1)*n-1)/b

theorem initialSum (hn : 0<n) (hq : 0<Q) (ha : Q+b=n*c) (z : ℕ) (hz : z≤n) :
    (∑ i ∈ range Q,if splitAt Q n i<z then (1:ℚ) else 0) +
    (∑ i ∈ range b,if color n b i<z then (1:ℚ) else 0)=↑(z*c) := by
  have eq : z*Q+z*b=z*c*n := by rw [← Nat.mul_add,ha];ring
  have le : z*b/n≤z*c := by
    rw [Nat.div_le_iff_le_mul_add_pred hn,mul_comm n (z*c)];omega
  have u : z*c-z*b/n≤Q := by
    have h := Nat.mul_le_mul_right Q hz
    rw [mul_comm n Q] at h
    have g := Nat.div_add_mod (z*b) n
    have k := Nat.mod_lt (z*b) hn
    rw [mul_comm n] at g
    have r : z*c*n - z*b/n*n < (Q+1)*n := by rw [add_mul,one_mul];omega
    rw [← Nat.sub_mul] at r
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right r)
  have v : z*b/n≤b := by
    have h := Nat.mul_le_mul_right b hz
    rw [mul_comm n b] at h
    exact Nat.div_le_of_le_mul (by rw [mul_comm n b];exact h)
  have s : (range Q).filter (fun i => splitAt Q n i<z)=range (z*c-z*b/n) := by
    ext i
    rw [mem_filter,mem_range,mem_range,splitAt,Nat.div_lt_iff_lt_mul hq,mul_comm n]
    have h : i<z*c-z*b/n ↔ i*n<z*Q := by
      rw [Nat.lt_sub_iff_add_lt,add_comm,← Nat.lt_sub_iff_add_lt,Nat.div_lt_iff_lt_mul hn,Nat.sub_mul]
      have := Nat.mul_pos (Nat.succ_pos i) hn;omega
    rw [← h]
    exact and_iff_right_of_imp (fun r => lt_of_lt_of_le r u)
  have t : (range b).filter (fun i => color n b i<z)=range (z*b/n) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    by_cases r : i<b
    · rw [and_iff_right r,color,Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt r),
        show i<z*b/n ↔ i+1≤z*b/n by omega, Nat.le_div_iff_mul_le hn] 
      have h : 1≤(i+1)*n := Nat.mul_pos (Nat.succ_pos i) hn;rw [Nat.sub_lt_iff_lt_add h];exact Nat.lt_succ_iff
    omega
  rw [← sum_filter,← sum_filter,s,t]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_add,Nat.sub_add_cancel le]

theorem bucket (hn : 0<n) (hq : 0<Q) (ha : Q+b=n*c) (z : ℕ) (hz : z<n) :
    (∑ i ∈ range Q,if splitAt Q n i=z then (1:ℚ) else 0) +
    (∑ i ∈ range b,if color n b i=z then (1:ℚ) else 0)=(c:ℚ) := by
  have e (x : ℕ) : (if x<z+1 then (1:ℚ) else 0) =
      (if x<z then 1 else 0)+(if x=z then 1 else 0) := by
    split_ifs <;> first | norm_num;done | omega
  have h := initialSum hn hq ha (z+1) hz
  simp only [e,sum_add_distrib] at h
  push_cast at h
  have k := initialSum hn hq ha z hz.le
  push_cast at k
  linarith
end Sq124
