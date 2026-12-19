import Check119.StocHash
namespace Sq124
open Finset StocLaw119 StocPeak119
variable {A m t : ℕ} [NeZero A]

def active (m b : ℕ) (z : Fin t → Fin A) (i : ℕ) : Option ℕ :=
  if i ∈ chosen m b z then some (raw m b b z i) else none

theorem valid {b : ℕ} (hb : 0<b) (m : ℕ) (z : Fin t → Fin A) :
    chosen m b z ⊆ range m ∧ (chosen m b z).card ≤ t ∧
    ∀ i ∈ chosen m b z,raw m b b z i<b := by
  have h : Good (· < m) (labels b z) t (stop m b z) := pick_good _ _ _
  refine ⟨image_subset_iff.mpr (fun i hi => mem_range.mpr (h.2 i (mem_range.mp hi)).1),
    card_image_le.trans ((card_range _).le.trans h.1),?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [raw_spec _ _ _ _ _ (mem_range.mp hj)]
  simpa using Nat.mod_lt (readW z j).val hb

theorem separate {b : ℕ} (hb : 0<b) (m : ℕ) (z : Fin t → Fin A) (g : ℕ → Option ℕ → ℚ) :
    ∏ i ∈ range m,g i (active m b z i) =
      pay b (fun i c => g i (some (c))) z (stop m b z) *
      ∏ i ∈ range m \ chosen m b z,g i none := by
  have h : Good (· < m) (labels b z) t (stop m b z) := pick_good _ _ _
  have inj : Set.InjOn (labels b z) (range (stop m b z)) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with a|a|a
    · exact (((h.2 j (mem_range.mp hj)).2 i a).ne e).elim
    · exact a
    exact (((h.2 i (mem_range.mp hi)).2 j a).ne e.symm).elim
  rw [← prod_sdiff (f:=fun i => g i (active m b z i)) (valid hb m z).1,mul_comm]
  congr 1
  · unfold chosen
    rw [prod_image inj]
    apply prod_congr rfl
    intro i hi
    rw [active,if_pos (show labels b z i ∈ chosen m b z from mem_image_of_mem _ hi),
      raw_spec _ _ _ _ _ (mem_range.mp hi)]
    simp
  · apply prod_congr rfl
    intro i hi
    rw [active,if_neg (mem_sdiff.mp hi).2]

theorem positive {b : ℕ} (hb : 0<b) (hA : m*b≤A) {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t)
    (g : ℕ → Option ℕ → ℚ) (outside : ∀ i ∈ range m,i ∉ J → ∀ x,g i x=1) :
    avg A t (fun z => ∏ i ∈ range m,g i (active m b z i)) =
      ∏ i ∈ J, ((∑ c ∈ range b,g i (some (c))) / A + (1-b/(A:ℚ))*g i none) := by
  let a := fun i => (∑ c ∈ range b,g i (some (c))) / b
  have off (i : ℕ) (hi : i ∈ range m) (out : i ∉ J) : a i = 1 := by
    simp [a,outside i hi out,hb.ne']
  simp_rw [separate hb]
  have hf (i : ℕ) (_ : i<m) : (∑ c ∈ range b,g i (some (c))) = (b:ℕ)*a i := by
    unfold a; field_simp
  rw [sampler hb hA _ a hf (fun S => ∏ i ∈ range m \ S,g i none)]
  change signed (range m) t ((b:ℕ)/(A:ℚ)) (weight (range m) a (fun i => g i none)) = _
  rw [project _ J _ _ a (fun i => g i none) small (fun i hi o => (off i hi o).trans (outside i hi o none).symm)]
  rw [← prod_subset sub (by intro i hi out;rw [off i hi out,outside i hi out];ring)]
  apply prod_congr rfl
  intro i _
  unfold a; field_simp

def state (m b : ℕ) (z : Fin t → Fin A) (i : ℕ) : Option ℕ :=
  if b=0 then none else active m b z i

theorem scan {b : ℕ} (hA : m*b≤A) {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t)
    (g : ℕ → Option ℕ → ℚ) (outside : ∀ i ∈ range m,i ∉ J → ∀ x,g i x=1) :
    avg A t (fun z => ∏ i ∈ range m,g i (state m b z i)) =
      ∏ i ∈ J, ((∑ c ∈ range b,g i (some (c))) / A + (1-b/(A:ℚ))*g i none) := by

  by_cases h : b=0
  · subst b
    have ha : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
    simp [state, avg]
    rw [← prod_subset sub (f:=fun i => g i none) (fun i hi ho => outside i hi ho none)]
    field_simp
  simpa [state,h] using positive (Nat.pos_of_ne_zero h) hA sub small g outside
end Sq124
