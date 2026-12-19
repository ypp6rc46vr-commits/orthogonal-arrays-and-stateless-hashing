import Check119.LinearBudget
namespace LinearCoin119
open LinearRepair119 Finset
variable {m b Q t k C : ℕ}

abbrev Labels (m b Q t : ℕ) := Extensions (∅ : Finset (Fin m)) b Q t

theorem valid (x : Labels m b Q t) :
    x.1.val ≤ 4*t ∧ (x.2.2.2.val:ℤ) < weights m b Q t x.1.val := by
  have h := x.2.2.2.isLt
  simp only [card_empty,Nat.zero_le,if_true] at h
  have v : (x.2.2.2.val:ℤ) < weights m b Q t x.1.val := by omega
  refine ⟨?_,v⟩
  by_contra! bad
  have := truncate (b:=b) (Q:=Q) (m:=m) bad
  omega

noncomputable def chance (H : ℕ → ℝ) (x : Labels m b Q t) :=
  let W := w m Q (Q+b) t x.1.val
  W / ((Q+b:ℕ):ℝ)^(16*t) * (1/H x.1.val) * (H x.1.val/(8*W))

theorem accepted (s : Small m b Q t) (H : ℕ → ℝ)
    (hh : ∀ k ≤ 4*t, 2*w m Q (Q+b) t k ≤ H k ∧ H k ≤ 8*w m Q (Q+b) t k) :
    (∑ x : Labels m b Q t, chance H x) = 1/8 ∧
    ∀ x : Labels m b Q t, (x.2.2.2.val:ℝ) < H x.1.val ∧
      (∑' i : ℕ, (7/8:ℝ)^i * chance H x) = 1/((Q+b:ℕ):ℝ)^(16*t) := by
  have p := s.primeSize
  have c : Fintype.card (Labels m b Q t) = (Q+b)^(16*t) := countAll s
  haveI : Nonempty (Labels m b Q t) := Fintype.card_pos_iff.mp (by rw [c]; positivity)
  have a (x : Labels m b Q t) : 0 < w m Q (Q+b) t x.1.val := pos p
  have d (x : Labels m b Q t) : 0 < H x.1.val := by
    linarith [a x,(hh _ (valid x).1).1]
  constructor
  · have z := success _ _ a d
    rw [c,Nat.cast_pow] at z
    exact z
  intro x
  refine ⟨?_,eventual (a x) (d x)⟩
  have u := (abs_lt.mp (relative s (valid x).1)).2
  have e : (1:ℝ)/2^(12*t) ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have i : (x.2.2.2.val:ℝ) < weights m b Q t x.1.val := by exact_mod_cast (valid x).2
  have l := (div_lt_iff₀ (a x)).mp (show (weights m b Q t x.1.val:ℝ) /
    w m Q (Q+b) t x.1.val < 2 by linarith)
  exact (i.trans l).trans_le (hh _ (valid x).1).1

theorem fine (s : Small m b Q t) (hk : k ≤ 4*t)
    (hm : m ≤ t^2) (ht : 2^(C+4) ≤ t)
    {v H : ℝ} (hv : 0 < v)
    (lo : v ≤ w m Q (Q+b) t k)
    (hi : w m Q (Q+b) t k ≤ (1+1/2^((C+4)*Nat.clog 2 m))*v)
    (l : 4*v < H) (u : H ≤ 8*v) :
    let η : ℝ := 1/2^((C+4)*Nat.clog 2 m)
    2*w m Q (Q+b) t k ≤ H ∧ H ≤ 8*w m Q (Q+b) t k ∧
    (weights m b Q t k:ℝ) < H ∧ (1-η)*v ≤ (weights m b Q t k:ℝ) ∧
    (weights m b Q t k:ℝ) ≤ (1+η)*(1+η)*v ∧
    H/(8*v) - H/(8*(1+η)*v) ≤ η := by
  have e : (1:ℝ)/2^((C+4)*Nat.clog 2 m) ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  exact enclose hv (by positivity) e (by positivity) e lo hi
    ((relative s hk).trans_le (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (cutoff hm ht)))) l u
end LinearCoin119
#print axioms LinearCoin119.valid
#print axioms LinearCoin119.accepted
#print axioms LinearCoin119.fine
