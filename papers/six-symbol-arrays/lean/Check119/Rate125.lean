import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Rate125

def D (t : ℕ) : ℕ :=
  if t ≤ 1 then 1 else if t = 2 then 8 else 2048 * t * D (t / 2)
termination_by t
decreasing_by omega

theorem step {t : ℕ} (ht : 3 ≤ t) : D t = 2048 * t * D (t/2) := by
  rw [D, if_neg (by omega), if_neg (by omega)]

theorem mono (s t : ℕ) (h : s ≤ t) : D s ≤ D t := by
  induction t using Nat.strong_induction_on generalizing s with
  | h t ih =>
    by_cases ht : t < 3
    · conv_lhs => rw [D]
      conv_rhs => rw [D]
      split_ifs <;> omega
    rw [step (by omega : 3 ≤ t)]
    by_cases hs : s < 3
    · have h1 := ih (t/2) (by omega) 1 (by omega)
      have h2 : D 1 = 1 := by rw [D]; decide
      have h3 := Nat.mul_le_mul_right 2048 (show 3 ≤ t by omega)
      have h4 := Nat.mul_le_mul_left (2048*t) h1
      rw [h2, mul_one] at h4
      conv_lhs => rw [D]
      split_ifs <;> omega
    rw [step (by omega : 3 ≤ s)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (ih (t/2) (by omega) (s/2) (by omega))

theorem size (t : ℕ) : D t ≤ 2^(25*t) ∧ D t ≤ (2048*t)^(Nat.log 2 t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < 3
    · have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases this with rfl|rfl|rfl <;> rw [D] <;> norm_num [Nat.log_of_one_lt_of_le]
    have hi := ih (t/2) (by omega)
    rw [step (by omega : 3 ≤ t)]
    constructor
    · calc
        _ ≤ 2^11 * 2^t * 2^(25*(t/2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2048 (Nat.lt_two_pow_self (n:=t)).le) hi.1
        _ ≤ _ := by
          rw [←pow_add, ←pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ t), pow_succ']
      exact Nat.mul_le_mul_left _ (hi.2.trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (show t/2 ≤ t by omega)) _))

theorem gate {L t : ℕ} (ht : 3 ≤ t) (hL : 2^(204*t) ≤ L) :
    2^(200*t) ≤ L/(100*t) ∧ 2^(204*(t/2)) ≤ L/(100*t) := by
  have hh : 100*t ≤ 2^(4*t) := by
    calc
      _ ≤ 2^7*2^t := Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self (n:=t)).le
      _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have a : 2^(200*t) ≤ L/(100*t) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 100*t)]
    refine (Nat.mul_le_mul_left _ hh).trans ?_
    rw [←pow_add, show 200*t+4*t = 204*t by omega]
    exact hL
  exact ⟨a, (Nat.pow_le_pow_right (by decide) (by omega)).trans a⟩


-- X = log₂ m, Y = log₂ M, Z = log₂ S. Only the displayed error majorant is assumed.
theorem join {X Y Z t G e η err : ℝ}
    (ht : 0 ≤ t) (hg : 0 ≤ G) (he : 0 ≤ e) (hr : η = 2048*t*e)
    (hx : X ≤ 201*t*G) (h : Y-t*X ≤ -η*G + err)
    (hc : err ≤ η*G/2) (hz : (t-e)*X ≤ Z) :
    Y ≤ (t-4*e)*X ∧ Y + 3*e*X ≤ Z := by
  have h1 := mul_le_mul_of_nonneg_left hx he
  have h2 := mul_nonneg (mul_nonneg ht hg) he
  rw [hr] at h hc
  constructor <;> linarith

theorem roots {F : Type} [CommRing F] {u v x y : F}
    (r : x^2+u*x+v = 0) (s : y^2+u*y+v = 0) [IsDomain F] (hne : x ≠ y) :
    2*x+u = x-y ∧ 2*y+u = -(x-y) ∧ 2*x+u ≠ 0 := by
  have h : (x-y)*(x+y+u) = 0 := by
    calc
      _ = (x^2+u*x+v)-(y^2+u*y+v) := by ring
      _ = 0 := by rw [r,s,sub_self]
  have a := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have b : 2*x+u = x-y := by
    calc
      _ = (x-y)+(x+y+u) := by ring
      _ = _ := by rw [a,add_zero]
  exact ⟨b, by
    calc
      _ = -(x-y)+(x+y+u) := by ring
      _ = _ := by rw [a,add_zero], (by rw [b]; exact sub_ne_zero.mpr hne)⟩

def pair {α : Type} (P : α → Equiv α α) (N : Equiv α α) : Equiv (α × α) (α × α) where
  toFun x := (P x.2 x.1,N x.2)
  invFun y := ((P (N.symm y.2)).symm y.1,N.symm y.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem cover {m t d Q L S V C : ℕ}
    (hbig : 2^(204*t) ≤ L → 2^512*t ≤ m ∧ (2^(140*t)*d*Q^2)^4 < V)
    (hsmall : L < 2^(204*t) → 2^(140*t)*Q^2 ≤ C^t)
    (hu : C^t*d ≤ S → 2^512*t ≤ m)
    (hl : 2^(204*t) ≤ L → d^(D t) ≥ m^(t*D t-1))
    (h : C^t*d ≤ S ∧ 1 ≤ C ∨ 2^(204*t) ≤ L ∧ m^(t*D t-1) ≤ S^(D t)) :
    (2^(204*t) ≤ L ∧ m^(t*D t-1) ≤ S^(D t) ∧ S^4 ≤ V) ∨
    (2^512*t ≤ m ∧ 2^(140*t)*d*Q^2 ≤ S) := by
  by_cases hL : 2^(204*t) ≤ L
  · by_cases hs : S^4 ≤ V
    · refine Or.inl ⟨hL,?_,hs⟩
      rcases h with ⟨ha,hc⟩|ha
      · have hd := Nat.mul_le_mul_right d (Nat.one_le_pow t C hc)
        rw [one_mul] at hd
        exact (hl hL).trans (Nat.pow_le_pow_left (hd.trans ha) _)
      exact ha.2
    refine Or.inr ⟨(hbig hL).1,?_⟩
    by_contra! hb
    exact hs ((Nat.pow_le_pow_left hb.le 4).trans (hbig hL).2.le)
  have ha := (h.resolve_right fun x => hL x.1).1
  exact Or.inr ⟨hu ha, by rw [mul_right_comm];exact (Nat.mul_le_mul_right d (hsmall (by omega))).trans ha⟩

theorem absorb {t : ℕ} (ht : 3 ≤ t) {B G E : ℝ} (hb : (2:ℝ)^(100*t) ≤ B)
    (hg : G = B^2) (he : E ≤ 2^(10*t)*B) :
    E ≤ (1/(D (t/2):ℝ))*G/2 := by
  have hp : (0:ℝ) < D (t/2) := by
    have h := mono 1 (t/2) (by omega)
    rw [show D 1 = 1 by rw [D];decide] at h
    exact_mod_cast h
  have hd : (D (t/2) : ℝ) ≤ 2^(25*(t/2)) := by exact_mod_cast (size (t/2)).1
  have aux : 2^(10*t)*(D (t/2):ℝ)*2 ≤ B := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (by positivity : (0:ℝ) ≤ 2^(10*t))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← pow_add, ← pow_succ]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)).trans hb
  have hn : 0 ≤ B := (by positivity : (0:ℝ) ≤ 2^(100*t)).trans hb
  refine he.trans ?_
  rw [hg,div_mul_eq_mul_div, one_mul, le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right aux hn]

theorem oriented {α : Type} (P : α → Equiv α α) (N : Equiv α α) :
    Function.Bijective (fun x : α × α => (P x.2 x.1,N x.2)) := (pair P N).bijective

theorem trade (i₀ i₁ j₀ j₁ j₂ : ℤ) :
    (i₁*j₁+i₀*j₂-i₀*j₁-i₁*j₂)+(i₀*j₀+i₁*j₂-i₁*j₀-i₀*j₂)
      = (i₁-i₀)*(j₁-j₀) := by ring

end Rate125
