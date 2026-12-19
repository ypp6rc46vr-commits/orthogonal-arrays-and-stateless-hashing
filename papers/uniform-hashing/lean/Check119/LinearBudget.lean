import Check119.LinearCompare
import Check119.LinearLabels

namespace LinearCoin119
open LinearRepair119
variable {m b Q t k C : ℕ}

theorem square (k : ℕ) : (k+1)^2 ≤ 4*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ (2:ℕ)]
    by_cases h : k < 2
    · interval_cases k <;> decide
    nlinarith

theorem cutoff (hm : m ≤ t^2) (ht : 2^(C+4) ≤ t) :
    (C+4)*Nat.clog 2 m ≤ 12*t := by
  have p : 1 < t := lt_of_lt_of_le (by exact Nat.one_lt_two_pow (by omega)) ht
  have l := Nat.clog_mono_right 2 ht
  rw [Nat.clog_pow _ _ (by decide)] at l
  have k : 0 < Nat.clog 2 t := by omega
  have ub : Nat.clog 2 m ≤ Nat.clog 2 t * 2 := by
    rw [Nat.clog_le_iff_le_pow (by decide),pow_mul]
    exact hm.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) t) 2)
  have c := square (Nat.clog 2 t).pred
  rw [show (Nat.clog 2 t).pred + 1 = Nat.clog 2 t from Nat.succ_pred_eq_of_pos k] at c
  nlinarith [Nat.pow_pred_clog_lt_self (by decide : 1 < 2) p,Nat.mul_le_mul l ub]

theorem resolution (s : Small m b Q t) (hk : k ≤ 4*t) (a : ℕ) (ha : a ≤ 12*t) :
    (2:ℝ)^a ≤ w m Q (Q+b) t k := by
  have h := s.heavy hk
  have p := pos (m:=m) (b:=b) (t:=t) (k:=k) s.primeSize
  have e : ((3:ℝ)/3^12)^t ≤ 1/2^(12*t) := by
    rw [pow_mul,show 1/(2^12:ℝ)^t = (1/2^12:ℝ)^t by rw [div_pow,one_pow]]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have r := h.trans (mul_le_mul_of_nonneg_right e p.le)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity),one_mul] at r
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha).trans r

theorem bill (s : Small m b Q t) (hk : k ≤ 4*t)
    (hm : m ≤ t^2) (ht : 2^(C+4) ≤ t) {H J X : ℝ}
    (h : 2*w m Q (Q+b) t k ≤ H)
    (hx : X ≤ 3) (hj : J ≤ H*(1/2^((C+4)*Nat.clog 2 m)+1/2^((C+4)*Nat.clog 2 m))+1) :
    (m:ℝ)^C * (X/2^((C+4)*Nat.clog 2 m)+J/H) ≤ 6/(m:ℝ)^4 := by
  have l := s.large
  have hr := resolution s hk _ (cutoff hm ht)
  have hw := pos (m:=m) (b:=b) (t:=t) (k:=k) s.primeSize
  have e : (m:ℝ)^C*(m:ℝ)^4 ≤ 2^((C+4)*Nat.clog 2 m) := by
    rw [← pow_add,mul_comm,pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) m) (C+4)
  exact rare (by positivity) (by linarith) (by exact_mod_cast (show 1 ≤ m by omega))
    (by positivity) e (by linarith) hx hj

theorem allAttempts {m C : ℕ} {F J P X H : ℝ} (hm : 1 ≤ m)
    (bill : (m:ℝ)^C * (X/P + J/H) ≤ 6/(m:ℝ)^4) :
    ∑' i : ℕ, (7/8:ℝ)^i * (F+(m:ℝ)^C*(X/P+J/H)) ≤ 8*F + 48 := by
  rw [restart]
  have u : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have v : 6/(m:ℝ)^4 ≤ 6 := div_le_self (by norm_num) (one_le_pow₀ u)
  linarith
end LinearCoin119
#print axioms LinearCoin119.square
#print axioms LinearCoin119.cutoff
#print axioms LinearCoin119.resolution
#print axioms LinearCoin119.bill
#print axioms LinearCoin119.allAttempts
