import Check119.Single124Joint
namespace Single124
open Finset Polynomial

/- Real parts of the five shifted multiplicative phases and the additive
   annihilator phases. The real-product bound follows by averaging the
   additive character and its conjugate. -/
def Phases (K : Type) [Fintype K] (B change : ℝ) :=
  ∃ (w : ℕ) (F : Fin 5 → K → ℝ) (P : Fin w → K → ℝ) (mask : K → ℝ), 0<w ∧
    (6*change=∑ x,(∑ j,F j x)*mask x) ∧
    (∀ x,mask x*w=∑ i,P i x) ∧
    ∀ j i,|∑ x,F j x*P i x|≤B

theorem reduce {K : Type} [Fintype K] {s r : ℝ} {t : ℕ}
    (h : Phases K (42*t*s) r) : |r|≤35*t*s := by
  obtain ⟨w,F,P,mask,hw,e,mix,b⟩ := h
  have eq : (6*r)*w=∑ j,∑ i,∑ x,F j x*P i x := by
    rw [e,sum_mul]
    simp_rw [mul_assoc,mix,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have bound : |(6*r)*w|≤∑ _j : Fin 5,∑ _i : Fin w,(42*t*s:ℝ) := by
    rw [eq]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ =>
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => b j i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg w : 0≤(w:ℝ))] at bound
  norm_num at bound
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<w by exact_mod_cast hw)
  linarith

theorem fromPhases {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    [Fintype K] {q A t l : ℕ} {s : ℝ} (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ)
    (f : K →+* L)
    (h : ∀ a b : Seed q A t,
      let W := ((poly ι a).map f)*((poly ι b).map f)^5
      (∃ r : L,W.eval r=0 ∧ (derivative W).eval r≠0) →
      W.roots.toFinset.card≤42*t → ∀ c<6,∀ j≤3,∀ i : ℕ,
      Phases K (42*t*s) (prefixSum (score ι x ell a b c) ((i+1)*(7^j*l)) -
        prefixSum (score ι x ell a b c) (i*(7^j*l)))) : Mixed ι x ell f t l s A := by
  intro a b W root count c hc j hj i
  exact reduce (h a b root count c hc j hj i)
end Single124
