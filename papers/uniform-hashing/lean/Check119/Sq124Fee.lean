import Check119.Sq124Interp
namespace Sq124

def band (m n q t F e w D : ℕ) :=
  ((2^(e-1)=2*F ∧ 4*q≤5*m) ∨ (e=1 ∧ q≤2*m)) ∧
    ((w=q ∧ D≤7*t) ∨ (2*w≤n ∧ D≤5*t) ∨ (w≤n ∧ D≤4*t))

theorem slots {L : ℕ} (a : 2≤L) (t : ℕ) : (L+5)*t≤(4*L-1)*t :=
  Nat.mul_le_mul_right t (by omega)

theorem fee {m n q t F e w D : ℕ} (f : 1≤F) (h : band m n q t F e w D) :
    2*t*n+2^(e-1)*D*(3*n+2*w)≤F*(44*t*n+35*t*m) := by
  let k := 2^(e-1)
  have a : k≤2*F ∧ 2*k*q≤5*F*m := by
    rcases h.1 with ⟨a,b⟩|⟨a,b⟩
    · unfold k;rw [a]
      exact ⟨le_rfl,by nlinarith only [Nat.mul_le_mul_left F b]⟩
    · unfold k;rw [a];norm_num
      constructor <;> nlinarith [Nat.mul_le_mul_right m f]
  have base := Nat.mul_le_mul_right (t*n) f
  have c := Nat.mul_le_mul_right (t*n) a.1
  change 2*t*n+k*D*(3*n+2*w)≤_
  rcases h.2 with ⟨s,d⟩|⟨s,d⟩|⟨s,d⟩
  · rw [s];nlinarith only [base,c,Nat.mul_le_mul_right t a.2,Nat.mul_le_mul_left (k*(3*n+2*q)) d]
  · nlinarith only [base,c,Nat.mul_le_mul_left (k*(3*n+2*w)) d,Nat.mul_le_mul_left (k*t) s,
      Nat.zero_le (F*t*m),Nat.zero_le (F*t*n)]
  · nlinarith only [base,c,Nat.mul_le_mul_left (k*(3*n+2*w)) d,Nat.mul_le_mul_left (k*t) s,
      Nat.zero_le (F*t*m),Nat.zero_le (F*t*n)]
end Sq124
