import Check119.Sq124Joint
namespace Sq124
open Single124 (Seed)
variable {K : Type} [Field K] {q s i j Q A L t : ℕ}

theorem digits (hi : i<q^s) (hj : j<q^s)
    (h : ∀ r,r<s → digit q r i=digit q r j) : i=j := by
  induction s generalizing i j with
  | zero => simp at hi hj;omega
  | succ s ih =>
    rw [pow_succ] at hi hj
    have hq : 0<q := Nat.pos_of_ne_zero (by intro h; simp [h] at hi)
    have d := ih ((Nat.div_lt_iff_lt_mul hq).mpr hi) ((Nat.div_lt_iff_lt_mul hq).mpr hj)
      (by intro r hr; simpa only [digit,Nat.div_div_eq_div_mul,pow_succ',Nat.succ_eq_add_one] using h (r+1) (by omega))
    have r := h 0 (by omega)
    simp only [digit,pow_zero,Nat.div_one] at r
    have e := Nat.mod_add_div i q
    rw [d,r,Nat.mod_add_div] at e
    exact e.symm

theorem recover (C : Codec K Q A t L) (bound : A≤q^(L+3))
    (a a' : Seed Q A t)
    (front : ∀ r : Fin (L+2),r.val<L → C.T a r=C.T a' r)
    (low : ∀ r : Fin (L+2),r.val<L → C.T a r=C.T a' r → C.low a.2 r=C.low a'.2 r)
    (tails : ∀ i : Fin (L+2),L ≤ i.val → ∀ j : Fin t,∃ r : Fin (L+2),r.val<L ∧
      (C.T a r=C.T a' r → C.low a.2 i j=C.low a'.2 i j))
    (high : ∀ j : Fin t,∀ k,k<L+3 → ∃ r : Fin (L+2),r.val<L ∧
      (C.T a r=C.T a' r → digit q k (a.1 j).val=digit q k (a'.1 j).val)) :
    a=a' := by
  apply Prod.ext
  · funext j
    apply Fin.ext
    apply digits ((a.1 j).isLt.trans_le bound) ((a'.1 j).isLt.trans_le bound)
    intro k hk
    obtain ⟨r,l,e⟩ := high j k hk
    exact e (front r l)
  apply C.unique
  funext i
  rcases lt_or_ge i.val L with h|h
  · exact low i h (front i h)
  funext j
  obtain ⟨r,l,e⟩ := tails i h j
  exact e (front r l)

theorem primeFee {m n w D : ℕ} (hw : w≤n ∨ w≤2*m) (hd : D≤9*t) :
    2*t*n+1*D*(3*n+2*w)≤47*t*n+36*t*m := by
  rcases hw with h|h <;> nlinarith [Nat.mul_le_mul_left t h,Nat.mul_le_mul_right (3*n+2*w) hd]
end Sq124
