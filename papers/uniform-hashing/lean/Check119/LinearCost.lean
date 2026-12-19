import Check119.LinearAccept
namespace LinearCoin119
open Finset LinearRepair119

noncomputable def prefixHits (P : ℕ) (lo hi : ℝ) : ℕ :=
  ((range P).filter (fun (x : ℕ) => (x:ℝ) ≤ P*hi ∧ (P:ℝ)*lo ≤ x+1)).card
noncomputable def indexHits (H : ℕ) (v η : ℝ) : ℕ :=
  ((range H).filter (fun (j : ℕ) => (1-η)*v ≤ (j:ℝ) ∧ (j:ℝ) ≤ (1+η)*(1+η)*v)).card

theorem comparisons {m b Q t k C H : ℕ} (s : Small m b Q t) (hk : k ≤ 4*t)
    (hm : m ≤ t^2) (ht : 2^(C+4) ≤ t)
    {v : ℝ} (hv : 0 < v) (lo : v ≤ w m Q (Q+b) t k)
    (hi : w m Q (Q+b) t k ≤ (1+1/2^((C+4)*Nat.clog 2 m))*v)
    (l : 4*v < H) (u : (H:ℝ) ≤ 8*v) (F : ℝ) :
    let P : ℕ := 2^((C+4)*Nat.clog 2 m)
    let η : ℝ := 1/P
    let X := prefixHits P (H/(8*(1+η)*v)) (H/(8*v))
    let J := indexHits H v η
    ∑' i : ℕ, (7/8:ℝ)^i * (F+(m:ℝ)^C*((X:ℝ)/P+(J:ℝ)/H)) ≤ 8*F + 48 := by
  intro P η X J
  have pp : 0 < P := by unfold P; positivity
  have e : η = 1/2^((C+4)*Nat.clog 2 m) := by simp [η,P]
  have pe : 0 < η := by unfold η; positivity
  have eh : η ≤ 1 := by rw [e]; exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  obtain ⟨hw,_,_,_,_,width⟩ := fine s hk hm ht hv lo hi l u
  rw [← e] at width
  have ord : (H:ℝ)/(8*(1+η)*v) ≤ H/(8*v) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hX : (X:ℝ) ≤ 3 := by
    have a : X ≤ 3 := prefixCost ord (by
      apply le_trans (mul_le_mul_of_nonneg_left width (Nat.cast_nonneg P))
      unfold η
      field_simp
      exact le_rfl)
    exact_mod_cast a
  have hJ : (J:ℝ) ≤ H*(η+η)+1 := labelCost hv pe.le pe.le eh l
  rw [e] at hJ
  have hm' := s.large
  apply allAttempts (by omega : 1 ≤ m)
  simpa only [P,Nat.cast_pow,Nat.cast_ofNat] using bill s hk hm ht hw hX hJ
end LinearCoin119
#print axioms LinearCoin119.comparisons
