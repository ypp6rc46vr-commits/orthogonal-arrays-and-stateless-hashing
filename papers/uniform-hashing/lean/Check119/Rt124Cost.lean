import Check119.Rt124Bucket
import Check119.Single124Joint
namespace Rt124

theorem necessary {m C q b k : ℕ} (hm : 0<m) (lo : 12≤b) (large : 10*m≤q)
    (cap : 10*m≤(2^b)^k) (cost : (8*(b+2))^(3*k)≤C)
    (test : (100*C)^4*q^2≤m^3) : 118<b := by
  by_contra! h
  have r : 2^b≤(8*(b+2))^12 := by interval_cases b <;> decide
  have l : 10*m≤(100*C)^4 := by
    apply cap.trans
    apply (Nat.pow_le_pow_left r k).trans
    rw [← pow_mul,show 12*k=3*k*4 by ring,pow_mul]
    exact Nat.pow_le_pow_left (by omega) 4
  have z : (10*m)*(10*m)^2≤m^3 := (Nat.mul_le_mul l (Nat.pow_le_pow_left large 2)).trans test
  nlinarith only [z,show 0<m^3 by positivity]

theorem limit {m t q C s : ℝ} (hs : s^2=q) (big : 10^10≤m) (lo : m≤q)
    (ct : 0≤C) (ht : 0≤t) (small : t^4≤m) (test : (100*C)^4*q^2≤m^3) :
    2*t+m/q^2+C*t*s < 11/1000*m := by
  have hm : 0<m := by linarith
  have hq : 0<q := by linarith
  have h : (100*C*t*s)^4 ≤ m^4 := by
    rw [mul_pow,mul_pow,show s^4=q^2 by rw [show 4=2*2 by decide,pow_mul,hs]]
    convert mul_le_mul test small (by positivity) (by positivity) using 1 <;> ring
  have r : 100*C*t*s ≤ m := le_of_pow_le_pow_left₀ (by decide : 4≠0) hm.le h
  have a : 10000*t≤m := by
    apply le_of_pow_le_pow_left₀ (by decide : 4≠0) hm.le
    rw [mul_pow]
    have b : (10000:ℝ)^4 ≤ m^3 := by
      have := pow_le_pow_left₀ (by norm_num) big 3
      norm_num at this
      linarith
    convert mul_le_mul b small (by positivity) (by positivity) using 1
  have v : m/q^2≤1 := by rw [div_le_iff₀ (by positivity : 0<q^2)]; nlinarith
  linarith

theorem highest {t p : ℕ} (hp : 3<p) (j : ℕ) (hj : j≤3*t) :
    let e := if 3*t+2<p then 1 else p
    2≤2+e*j ∧ 2+e*j≤2+3*t*e ∧ ¬p∣2+e*j := by
  dsimp
  split
  · simp only [one_mul,mul_one]
    exact ⟨by omega,by omega,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  · refine ⟨by omega,by nlinarith [Nat.mul_le_mul_left p hj],?_⟩
    rw [← Nat.dvd_add_iff_left (dvd_mul_right p j)]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

theorem exponent {p t : ℕ} (h : 1≤t) :
    (if 3*t+2<p then 1 else p)≤5*t := by split <;> omega
end Rt124
