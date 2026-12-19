import Check119.LinearCoins
namespace LinearCoin119
open Finset

theorem spread {S : Finset ℕ} {a b : ℝ} (mem : ∀ x ∈ S, a ≤ x ∧ (x:ℝ) ≤ b)
    (hab : a ≤ b) : (S.card:ℝ) ≤ b-a+1 := by
  by_cases h : S.Nonempty
  · let l := S.min' h
    let u := S.max' h
    have inc : S ⊆ Icc l u := by
      intro x hx
      exact mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩
    have hl : l ∈ S := min'_mem _ _
    have hu : u ∈ S := max'_mem _ _
    have c := card_le_card inc
    rw [Nat.card_Icc] at c
    have le : l ≤ u := le_max' _ _ hl
    have aux : (S.card:ℝ) + l ≤ (u:ℝ)+1 := by exact_mod_cast (show S.card+l ≤ u+1 by omega)
    linarith [(mem l hl).1,(mem u hu).2]
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    linarith

theorem prefixCost {P : ℕ} {a b : ℝ} (hab : a ≤ b) (width : P * (b-a) ≤ 1) :
    ((range P).filter (fun (x : ℕ) => (x:ℝ) ≤ P*b ∧ (P:ℝ)*a ≤ x+1)).card ≤ 3 := by
  have non := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg P : (0:ℝ) ≤ P)
  suffices h : (((range P).filter (fun (x : ℕ) => (x:ℝ) ≤ P*b ∧ (P:ℝ)*a ≤ x+1)).card : ℝ) ≤ 3 by
    exact_mod_cast h
  refine (spread (a := P*a-1) (b := P*b) ?_ (by linarith)).trans (by linarith)
  intro x hx
  obtain ⟨-,h,k⟩ := mem_filter.mp hx
  exact ⟨by linarith,h⟩

theorem labelCost {H : ℕ} {v ρ η : ℝ} (hv : 0 < v) (hr : 0 ≤ ρ)
    (he : 0 ≤ η) (h1 : η ≤ 1) (hh : 4*v < H) :
    (((range H).filter (fun (j : ℕ) => (1-ρ)*v ≤ (j:ℝ) ∧ (j:ℝ) ≤ (1+ρ)*(1+η)*v)).card : ℝ)
      ≤ H*(ρ+η)+1 := by
  have p : 0 ≤ ρ*v := by positivity
  have q : 0 ≤ η*v := by positivity
  have r : 0 ≤ ρ*η*v := by positivity
  refine (spread (a := (1-ρ)*v) (b := (1+ρ)*(1+η)*v)
    (fun _ h => (mem_filter.mp h).2) (by linarith)).trans ?_
  linarith [mul_le_mul_of_nonneg_right hh.le (show 0 ≤ ρ+η by positivity),
    mul_le_mul_of_nonneg_left h1 p]

theorem enclose {v w c ρ η H : ℝ} (hv : 0 < v) (he : 0 ≤ η) (he1 : η ≤ 1)
    (hr : 0 ≤ ρ) (hr1 : ρ ≤ 1) (ha : v ≤ w) (hb : w ≤ (1+η)*v)
    (hc : |c/w-1| < ρ) (h4 : 4*v < H) (h8 : H ≤ 8*v) :
    2*w ≤ H ∧ H ≤ 8*w ∧ c < H ∧ (1-ρ)*v ≤ c ∧ c ≤ (1+ρ)*(1+η)*v ∧
    H/(8*v) - H/(8*(1+η)*v) ≤ η := by
  have hw := hv.trans_le ha
  obtain ⟨l,u⟩ := abs_lt.mp hc
  have lo := (lt_div_iff₀ hw).mp (show 1-ρ < c/w by linarith)
  have hi := (div_lt_iff₀ hw).mp (show c/w < 1+ρ by linarith)
  have hh : 2*w ≤ H := by nlinarith
  refine ⟨hh,by linarith,by nlinarith,by nlinarith,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+ρ by positivity)]
  · have e : 0 < 1+η := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h8 he,show 0 ≤ η^2*v by positivity]

theorem rare {H P M B J X : ℝ} (hp : 0 < P) (hh : 0 < H) (hm : 1 ≤ M)
    (hb : 0 ≤ B) (size : B*M^4 ≤ P) (large : P ≤ H)
    (hx : X ≤ 3) (hj : J ≤ H*(1/P+1/P)+1) :
    B*(X/P + J/H) ≤ 6/M^4 := by
  have a : J/H ≤ 3/P := by
    apply (div_le_iff₀ hh).mpr
    apply hj.trans
    field_simp
    linarith
  have l : X/P + J/H ≤ 6/P := by
    rw [show (6:ℝ)/P = 3/P + 3/P by ring]
    exact add_le_add (div_le_div_of_nonneg_right hx hp.le) a
  apply (mul_le_mul_of_nonneg_left l hb).trans
  have : 0 < M := by linarith
  field_simp
  linarith
end LinearCoin119
#print axioms LinearCoin119.spread
#print axioms LinearCoin119.prefixCost
#print axioms LinearCoin119.labelCost
#print axioms LinearCoin119.enclose
#print axioms LinearCoin119.rare
