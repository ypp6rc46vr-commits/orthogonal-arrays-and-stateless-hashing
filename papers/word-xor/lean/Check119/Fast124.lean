import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Fast124

theorem support (n U j : ℕ) (size : U≤j) (keep : 15*j≤16*n) :
    U ≤ 2*n := by omega

theorem light (U R B P T G : ℕ) (p : 0<P) (ceil : U*R ≤ B*P)
    (hit : 3*B ≤ 4*(T+G)) (heavy : 8*P*T<2*U*R) :
    2*G≥B := by
  have e : 4*T < B := by
    apply (Nat.mul_lt_mul_left p).mp
    nlinarith
  omega

theorem weight (U R B P G L M W : ℕ) (ceil : U*R ≤ B*P)
    (good : B ≤ 2*G) (width : M ≤ 8*R*L)
    (dist : G*P*L ≤ 64*W) : U*M≤1024*W := by
  have h := Nat.mul_le_mul_right L (ceil.trans (Nat.mul_le_mul_right P good))
  have e := Nat.mul_le_mul_left U width
  linarith

theorem address (U M g v : ℕ) (hv : v<U*g) (h : g≤M) :
    v/g < U ∧ v%g < M := by
  have gp : 0<g := by by_contra! hn;rw [show g=0 by omega,mul_zero] at hv;omega
  exact ⟨(Nat.div_lt_iff_lt_mul gp).mpr hv,(Nat.mod_lt _ gp).trans_le h⟩

theorem rankgap (D r t a : ℕ) (size : 256*D ≤ r)
    (drop : 128*a+t*r≤64*t*r^2) :
    256*(a+t*D) + t*r ≤ 128*t*r^2 := by
  linarith [Nat.mul_le_mul_left t size]

theorem indices (L w u t K b j : ℕ) (old : w*u ≤ L) (read : j ≤ t*K) :
    (2:ℕ)^(L-w*u)*2^(b*(t*K-j))*2^(b*j)=2^(L+t*K*b-w*u) := by
  rw [←pow_add,←pow_add,Nat.mul_sub]
  congr 1
  have e : b*j≤b*(t*K) := Nat.mul_le_mul_left b read
  rw [mul_comm (t*K)];omega

theorem table (b c t K L Q : ℕ) (hb : 0<b)
    (high : c*b≤L+b) (big : 8*L≤b*Q) (en : t*K*b ≤ L) (le : b ≤ L) :
    2*(t*K+c) ≤ Q := by
  by_contra! hn;have e := Nat.mul_lt_mul_left hb |>.mpr hn
  linarith
end Fast124
