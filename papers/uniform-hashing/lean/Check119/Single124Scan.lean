import Check119.StocHash
namespace Single124
open Finset StocLaw119 StocPeak119
variable {A m t : ℕ} [NeZero A]

def state (m : ℕ) (z : Fin t → Fin A) (i : ℕ) : Option ℕ :=
  if i ∈ chosen m 5 z then some (raw m 6 5 z i) else none

theorem valid (m : ℕ) (z : Fin t → Fin A) :
    chosen m 5 z ⊆ range m ∧ (chosen m 5 z).card ≤ t ∧
    ∀ i ∈ chosen m 5 z,1≤raw m 6 5 z i ∧ raw m 6 5 z i≤5 := by
  have h : Good (· < m) (labels 5 z) t (stop m 5 z) := pick_good _ _ _
  refine ⟨image_subset_iff.mpr (fun i hi => mem_range.mpr (h.2 i (mem_range.mp hi)).1),
    card_image_le.trans ((card_range _).le.trans h.1),?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [raw_spec _ _ _ _ _ (mem_range.mp hj)]
  omega

theorem separate (m : ℕ) (z : Fin t → Fin A) (g : ℕ → Option ℕ → ℚ) :
    ∏ i ∈ range m,g i (state m z i) =
      pay 5 (fun i c => g i (some (1+c))) z (stop m 5 z) *
      ∏ i ∈ range m \ chosen m 5 z,g i none := by
  have h : Good (· < m) (labels 5 z) t (stop m 5 z) := pick_good _ _ _
  have inj : Set.InjOn (labels 5 z) (range (stop m 5 z)) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with a|a|a
    · exact (((h.2 j (mem_range.mp hj)).2 i a).ne e).elim
    · exact a
    exact (((h.2 i (mem_range.mp hi)).2 j a).ne e.symm).elim
  rw [← prod_sdiff (f:=fun i => g i (state m z i)) (valid m z).1,mul_comm]
  congr 1
  · unfold chosen
    rw [prod_image inj]
    apply prod_congr rfl
    intro i hi
    rw [state,if_pos (show labels 5 z i ∈ chosen m 5 z from mem_image_of_mem _ hi),
      raw_spec _ _ _ _ _ (mem_range.mp hi)]
  · apply prod_congr rfl
    intro i hi
    rw [state,if_neg (mem_sdiff.mp hi).2]

theorem scan (hA : m*5≤A) {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t)
    (g : ℕ → Option ℕ → ℚ) (outside : ∀ i ∈ range m,i ∉ J → ∀ x,g i x=1) :
    avg A t (fun z => ∏ i ∈ range m,g i (state m z i)) =
      ∏ i ∈ J, ((∑ c ∈ range 5,g i (some (1+c))) / A + (1-5/(A:ℚ))*g i none) := by
  let a := fun i => (∑ c ∈ range 5,g i (some (1+c))) / 5
  have off (i : ℕ) (hi : i ∈ range m) (out : i ∉ J) : a i = 1 := by
    norm_num [a,outside i hi out]
  simp_rw [separate]
  have hf (i : ℕ) (_ : i<m) : (∑ c ∈ range 5,g i (some (1+c))) = (5:ℕ)*a i := by
    unfold a;push_cast;ring
  rw [sampler (by decide : 0<5) hA _ a hf (fun S => ∏ i ∈ range m \ S,g i none)]
  change signed (range m) t ((5:ℕ)/(A:ℚ)) (weight (range m) a (fun i => g i none)) = _
  rw [project _ J _ _ a (fun i => g i none) small (fun i hi o => (off i hi o).trans (outside i hi o none).symm)]
  rw [← prod_subset sub (by intro i hi out;rw [off i hi out,outside i hi out];ring)]
  apply prod_congr rfl
  intro i _
  unfold a;push_cast;ring
end Single124
