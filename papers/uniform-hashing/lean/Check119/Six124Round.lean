import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace Six124

def nearest (m l : ℕ) := (m+l/2)/l

theorem tight {l : ℕ} (h : l%2=1) (m : ℕ) :
    2*(nearest m l*l)<2*m+l ∧ 2*m<2*(nearest m l*l)+l := by
  unfold nearest
  have p : 0<l := by omega
  have a := Nat.div_mul_le_self (m+l/2) l
  have b := Nat.lt_mul_div_succ (m+l/2) p
  rw [Nat.mul_add,Nat.mul_one,mul_comm l] at b
  omega

theorem first {l m : ℕ} (h : l%2=1) (s : 10*m≤7*l) :
    nearest m l≤1 := by
  have a := tight h m
  by_contra! hh
  have := Nat.mul_le_mul_right l hh
  omega

theorem step {l : ℕ} (h : l%2=1) (m : ℕ) :
    nearest m l ≤ 7*nearest m (7*l)+3 ∧ 7*nearest m (7*l) ≤ nearest m l+3 := by
  have a := tight h m
  have b := tight (l:=7*l) (by omega) m
  rw [show nearest m (7*l)*(7*l)=7*(nearest m (7*l)*l) by ring] at b
  constructor
  · by_contra! hh
    have d := Nat.mul_le_mul_right l hh
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc 7 (nearest m (7*l)) l] at d
    omega
  · by_contra! hh
    have d := Nat.mul_le_mul_right l hh
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc 7 (nearest m (7*l)) l] at d
    omega

theorem walk (G : ℕ → ℝ) (B : ℝ) (pos : 0≤B) (l : ℕ)
    (bound : ∀ i, |G ((i+1)*l)-G (i*l)| ≤ B)
    (i j n : ℕ) (a : i≤j+n) (b : j≤i+n) : |G (i*l)-G (j*l)| ≤ n*B := by
  have f (x k : ℕ) : |G ((x+k)*l)-G (x*l)|≤k*B := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,Nat.cast_succ]
      have p := abs_le.mp (bound (x+k))
      have q := abs_le.mp ih
      rw [abs_le];constructor <;> linarith
  rcases le_total i j with le|le
  · rw [abs_sub_comm]
    have u := f i (j-i)
    rw [Nat.add_sub_of_le le] at u
    exact u.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j-i≤n by omega)) pos)
  have u := f j (i-j)
  rw [Nat.add_sub_of_le le] at u
  exact u.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i-j≤n by omega)) pos)

def atGrid (m l : ℕ) := nearest m l*l

theorem jump (G : ℕ → ℝ) (B : ℝ) (pos : 0≤B) (l m : ℕ) (odd : l%2=1)
    (bound : ∀ i, |G ((i+1)*l)-G (i*l)| ≤ B) :
    |G (atGrid m l)-G (atGrid m (7*l))| ≤ 3*B := by
  have h := walk G B pos l bound _ _ _ (step odd m).1 (step odd m).2
  rw [mul_comm 7 (nearest _ _),Nat.mul_assoc] at h
  simpa [atGrid] using h

theorem signed (G : ℕ → ℝ) (zero : G 0=0) (B : ℝ) (pos : 0≤B)
    (l m : ℕ) (odd : l%2=1) (scale : 10*m≤2401*l)
    (bound : ∀ r ∈ [l,7*l,7*(7*l),7*(7*(7*l))],∀ i : ℕ, |G ((i+1)*r)-G (i*r)| ≤ B) :
    |G (atGrid m l)| ≤ 10*B := by
  have a := abs_le.mp (jump G B pos l m odd (bound l (by simp)))
  have b := abs_le.mp (jump G B pos (7*l) m (by omega) (bound (7*l) (by simp)))
  have c := abs_le.mp (jump G B pos (7*(7*l)) m (by omega) (bound (7*(7*l)) (by simp)))
  let r := 7*(7*(7*l))
  have f := first (l:=r) (m:=m) (by unfold r;omega) (by unfold r;omega)
  have d := walk G B pos r (bound r (by simp [r])) (nearest m r) 0 1 (by omega) (by omega)
  rw [zero_mul,zero,sub_zero,Nat.cast_one,one_mul] at d
  have e : |G (atGrid m (7*(7*(7*l))))|≤B := d
  rw [abs_le] at e ⊢
  constructor <;> linarith
end Six124
