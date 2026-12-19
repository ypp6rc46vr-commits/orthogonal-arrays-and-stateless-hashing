import Check119.Six124Round
import Check119.Six124Constants
namespace Single124
open Six124

theorem intervals (G : ℕ → ℝ) (z : G 0=0) (B : ℝ) (p : 0≤B)
    (m j l : ℕ) (odd : l%2=1) (scale : 10*m≤7^(j+1)*l)
    (bound : ∀ a≤j,∀ i : ℕ, |G ((i+1)*(7^a*l))-G (i*(7^a*l))|≤B) :
    |G (atGrid m l)|≤(1+3*(j:ℝ))*B := by
  induction j generalizing l with
  | zero =>
    have a := first odd (m:=m) (by simpa using scale)
    have h := walk G B p l (by simpa using bound 0 le_rfl) (nearest m l) 0 1 (by omega) (by omega)
    simpa [z,atGrid] using h
  | succ j ih =>
    have r := jump G B p l m odd (by simpa using bound 0 (by omega))
    have b := ih (7*l) (by omega) (by rw [pow_succ,mul_assoc] at scale;exact scale)
      (by intro a h;simpa only [pow_succ,mul_assoc] using bound (a+1) (by omega))
    rw [abs_le] at r b ⊢
    push_cast
    constructor <;> linarith

theorem estimate (G : ℕ → ℝ) (z : G 0=0) (D s : ℝ) (ps : 0≤s)
    (m t j l : ℕ) (odd : l%2=1) (scale : 10*m≤7^(j+1)*l)
    (bound : ∀ a≤j,∀ i : ℕ, |G ((i+1)*(7^a*l))-G (i*(7^a*l))|≤35*t*s)
    (exc : |(D-1/6)*m-G m|≤44*t)
    (rest : |G m-G (atGrid m l)|≤(l:ℝ)/2) :
    |D-1/6| * m ≤ 44*t+(l:ℝ)/2+35*(1+3*(j:ℝ))*t*s := by
  have h := intervals G z _ (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) ps)
    m j l odd scale bound
  rw [show |D-1/6| * m=|(D-1/6)*m| by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m : 0≤(m:ℝ))]]
  rw [abs_le] at h exc rest ⊢
  constructor <;> linarith

theorem sharp {D s : ℝ} {m t l : ℕ} (hm : 1≤m) (hi : 2401*l≤70*m)
    (hs : s^2=2401*l) (ht : (100000*(t:ℝ))^2≤m)
    (h : |D-1/6| * m ≤ 44*t+(l:ℝ)/2+35*(1+3*(3:ℝ))*t*s) :
    |D-1/6|<45/1000 ∧ D<1/4 := by
  have a : 1≤(m:ℝ) := by exact_mod_cast hm
  have b : 2401*(l:ℝ)≤70*m := by exact_mod_cast hi
  have u := ratio a (Nat.cast_nonneg _) hs b (by norm_num) ht
  have d : |D-1/6|<45/1000 := by
    apply lt_of_mul_lt_mul_right _ (show 0≤(m:ℝ) by linarith)
    linarith
  exact ⟨d,by linarith [(abs_lt.mp d).2]⟩
end Single124
