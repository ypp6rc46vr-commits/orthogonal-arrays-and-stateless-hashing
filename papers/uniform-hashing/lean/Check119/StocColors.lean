import Check119.StocDraw
import Check119.StocPeakSum

namespace StocLaw119
open Finset StocPeak119
variable {A t m r : ℕ}

theorem avg_sum {ι : Type} (I : Finset ι) (f : (Fin t → Fin A) → ι → ℚ) :
    avg A t (fun z => ∑ i ∈ I, f z i) = ∑ i ∈ I, avg A t (fun z => f z i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

theorem avg_scale (d : ℚ) (f : (Fin t → Fin A) → ℚ) :
    avg A t (fun z => f z * d) = avg A t f * d := by
  unfold avg
  rw [← sum_mul]
  ring

variable [NeZero A]
theorem sorted_mean (hr : 0 < r) (hA : m*r ≤ A)
    (f : ℕ → ℕ → ℚ) (a : ℕ → ℚ) (hf : ∀ i < m, (∑ c ∈ range r, f i c) = r * a i)
    {D S : Finset ℕ} (dm : D ⊆ range m) (dt : D.card ≤ t) (sd : S ⊆ D) :
    avg A t (fun z => if Hits (labels r z) D S then pay r f z S.card else 0) =
      ((r:ℚ)/A)^D.card * ∏ i ∈ S, a i := by
  let u := fun i => if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
  let v := fun i => if h : i < (D \ S).card then (D \ S).orderEmbOfFin rfl (Fin.rev ⟨i,h⟩) else 0
  have hu (i) (h : i < S.card) : u i < m := by
    simp only [u,dif_pos h]
    exact mem_range.mp (dm (sd (S.orderEmbOfFin_mem _ _)))
  have hv (i) (h : i < (D \ S).card) : v i < m := by
    simp only [v,dif_pos h]
    exact mem_range.mp (dm (mem_sdiff.mp ((D \ S).orderEmbOfFin_mem _ _)).1)
  have sz : S.card + (D \ S).card = D.card := by rw [add_comm,card_sdiff_add_card_eq_card sd]
  have h := sz.le.trans dt
  have e := score_mean S.card (D \ S).card u v f a h hr hA hu hv hf
  have prodU : (∏ i : Fin S.card, a (u i.val)) = ∏ i ∈ S, a i := by
    have img := S.image_orderEmbOfFin_univ rfl
    have z := prod_image (f:=a) (s:=univ) (S.orderEmbOfFin (k:=S.card) rfl).injective.injOn
    rw [img] at z
    simpa [u] using z.symm
  rw [sz,prodU] at e
  refine Eq.trans ?_ e
  apply congrArg (avg A t)
  funext z
  rw [score_word _ _ _ _ _ _ h]
  simp only [Hits,u,v,Fin.isLt,dif_pos,Fin.eta]

def stop (m r : ℕ) (z : Fin t → Fin A) := pick (· < m) (labels r z) t
def chosen (m r : ℕ) (z : Fin t → Fin A) := (range (stop m r z)).image (labels r z)

theorem sampler (hr : 0 < r) (hA : m*r ≤ A)
    (f : ℕ → ℕ → ℚ) (a : ℕ → ℚ) (hf : ∀ i < m, (∑ c ∈ range r, f i c) = r * a i)
    (g : Finset ℕ → ℚ) :
    avg A t (fun z => pay r f z (stop m r z) * g (chosen m r z)) =
      signed (range m) t ((r:ℚ)/A) (fun S => (∏ i ∈ S, a i)*g S) := by
  let term := fun (z : Fin t → Fin A) D S => if Hits (labels r z) D S
    then (-1:ℚ)^(D \ S).card * (pay r f z S.card * g S) else 0
  have rep (z : Fin t → Fin A) : pay r f z (stop m r z) * g (chosen m r z) =
      ∑ D ∈ (range m).powerset with D.card ≤ t, ∑ S ∈ D.powerset, term z D S :=
    rearrange (labels r z) m t (fun k S => pay r f z k * g S)
  simp_rw [rep]
  unfold signed
  rw [avg_sum]
  apply sum_congr rfl
  intro D hD
  obtain ⟨hm,ht⟩ := mem_filter.mp hD
  rw [avg_sum,mul_sum]
  apply sum_congr rfl
  intro S hS
  have one (z : Fin t → Fin A) : term z D S =
      (if Hits (labels r z) D S then pay r f z S.card else 0) *
        ((-1:ℚ)^(D \ S).card * g S) := by
    unfold term
    split <;> ring
  simp_rw [one]
  rw [avg_scale,sorted_mean hr hA f a hf (mem_powerset.mp hm) ht (mem_powerset.mp hS)]
  ring

theorem colors (hr : 0 < r) (hA : m*r ≤ A)
    (f : ℕ → ℕ → ℚ) (a : ℕ → ℚ) (hf : ∀ i < m, (∑ c ∈ range r, f i c) = r * a i)
    (E : Finset ℕ) :
    avg A t (fun z => if chosen m r z = E then pay r f z (stop m r z) else 0) =
      (∏ i ∈ E, a i) * avg A t (fun z => if chosen m r z = E then 1 else 0) := by
  let g := fun S => if S = E then (1:ℚ) else 0
  have a1 := sampler (t:=t) hr hA f a hf g
  have a2 := sampler (t:=t) hr hA (fun _ _ => 1) (fun _ => 1) (by simp) g
  simp only [pay,prod_const_one,one_mul] at a2
  have ident : (fun S => (∏ i ∈ S,a i) * g S) = fun S => g S * ∏ i ∈ E,a i := by
    funext S
    by_cases e : S = E <;> simp [e,g]
  rw [ident] at a1
  have scale : signed (range m) t ((r:ℚ)/A) (fun S => g S * ∏ i ∈ E,a i) =
      (∏ i ∈ E,a i) * signed (range m) t ((r:ℚ)/A) g := by
    unfold signed
    rw [mul_comm]
    simp only [sum_mul,mul_assoc]
  rw [scale,← a2] at a1
  simpa only [g,mul_ite,mul_one,mul_zero] using a1

end StocLaw119
#print axioms StocLaw119.avg_sum
#print axioms StocLaw119.avg_scale
#print axioms StocLaw119.sorted_mean
#print axioms StocLaw119.sampler
#print axioms StocLaw119.colors
