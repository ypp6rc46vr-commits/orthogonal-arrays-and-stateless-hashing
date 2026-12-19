import Check119.StocPolynomial
import Check119.StocPeakScan

namespace StocLaw119
open Finset StocPeak119
variable {A p m t n r c : ℕ} [NeZero A]

def raw (m n r : ℕ) (z : Fin t → Fin A) (i : ℕ) :=
  ∑ j ∈ range (stop m r z),
    if labels r z j = i then n-r + (readW z j).val % r else 0

theorem raw_spec (m n r : ℕ) (z : Fin t → Fin A) (j : ℕ) (hj : j < stop m r z) :
    raw m n r z (labels r z j) = n-r + (readW z j).val % r := by
  have h : Good (· < m) (labels r z) t (stop m r z) := pick_good _ _ _
  unfold raw
  rw [sum_eq_single_of_mem j (mem_range.mpr hj),if_pos rfl]
  intro b hb ne
  apply if_neg
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ((h.2 j hj).2 b lt).ne
  · exact ((h.2 b (mem_range.mp hb)).2 j gt).ne'

variable [Fact p.Prime]

def output (m n r : ℕ) (z : Fin t → Fin A) (w : Fin t → Fin p) (i : ℕ) :=
  if i ∈ chosen m r z then raw m n r z i else (polynomial w i).val % n

theorem output_lt (m : ℕ) (hn : 0 < n) (hr : 0 < r) (le : r ≤ n)
    (z : Fin t → Fin A) (w : Fin t → Fin p) (i : ℕ) :
    output m n r z w i < n := by
  unfold output
  split
  next h =>
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [raw_spec m n r z j (mem_range.mp hj)]
    have := Nat.mod_lt (readW z j).val hr
    omega
  exact Nat.mod_lt _ hn

def fcol (n r : ℕ) (J : Finset ℕ) (y : ℕ → ℕ) (i j : ℕ) : ℚ :=
  if i ∈ J → n-r+j = y i then 1 else 0

theorem individual (m n r : ℕ) (J : Finset ℕ) (y : ℕ → ℕ) (z : Fin t → Fin A)
    (w : Fin t → Fin p) :
    (if ∀ i ∈ J, output m n r z w i = y i then (1:ℚ) else 0) =
      pay r (fcol n r J y) z (stop m r z) *
        ∏ i : ↥J, if i.val ∉ chosen m r z → (values J w i).val % n = y i.val
          then (1:ℚ) else 0 := by
  unfold pay fcol
  rw [prod_boole,prod_boole]
  have eqv : (∀ i ∈ J, output m n r z w i = y i) ↔
      (∀ j ∈ range (stop m r z), labels r z j ∈ J →
        n-r + (readW z j).val % r = y (labels r z j)) ∧
      (∀ i : ↥J, i ∈ (univ : Finset ↥J) → i.val ∉ chosen m r z →
        (values J w i).val % n = y i.val) := by
    constructor
    · intro h
      constructor
      · intro j hj hJ
        have a := h _ hJ
        rw [output,if_pos (show labels r z j ∈ chosen m r z from mem_image_of_mem _ hj),raw_spec _ _ _ _ _ (mem_range.mp hj)] at a
        exact a
      · intro i _ hi
        simpa [output,hi,values] using h i.val i.property
    · rintro ⟨h1,h2⟩ i hi
      unfold output
      split
      next h =>
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        rw [raw_spec _ _ _ _ _ (mem_range.mp hj)]
        exact h1 _ hj hi
      next h => exact h2 ⟨i,hi⟩ (mem_univ _) h
  rw [if_congr eqv rfl rfl]
  split_ifs <;> simp_all

def bres (n r c p : ℕ) (J : Finset ℕ) (y : ℕ → ℕ) (i : ℕ) :=
  if i ∈ J then ((c:ℚ) - missing n r (y i))/p else 1

theorem fixed_seed (hp : m < p) (le : r ≤ n) (hc : 0 < c) (eq : p+r=n*c)
    {J : Finset ℕ} (hj : J ⊆ range m) (ht : J.card = t)
    (y : ℕ → ℕ) (hy : ∀ i ∈ J, y i < n) (z : Fin t → Fin A) :
    avg p t (fun w => if ∀ i ∈ J, output m n r z w i = y i then (1:ℚ) else 0) =
      pay r (fcol n r J y) z (stop m r z) *
        ∏ i ∈ range m \ chosen m r z, bres n r c p J y i := by
  let f := fun i (b : Fin p) =>
    if i ∉ chosen m r z → b.val % n = y i then (1:ℚ) else 0
  have a := polynomial_mean hp hj ht f
  have b : (∏ i ∈ J, (∑ w, f i w) / (p:ℚ)) =
      ∏ i ∈ range m \ chosen m r z, bres n r c p J y i := by
    have g : (∏ i ∈ J, (∑ w, f i w) / (p:ℚ)) =
        ∏ i ∈ J \ chosen m r z, bres n r c p J y i := by
      rw [show J \ chosen m r z = J.filter (fun i => i ∉ chosen m r z) by ext; simp,
        prod_filter]
      apply prod_congr rfl
      intro i hi
      by_cases h : i ∈ chosen m r z
      · simp [f,h]
        exact div_self (by exact_mod_cast NeZero.ne p)
      · simp only [f,h,not_false_eq_true,true_implies,bres,if_pos hi,if_pos]
        rw [residue le hc eq (hy _ hi)]
    rw [g]
    refine prod_subset (sdiff_subset_sdiff hj Subset.rfl) ?_
    intro i hi ni
    have no : i ∉ J := fun ji => ni (mem_sdiff.mpr ⟨ji,(mem_sdiff.mp hi).2⟩)
    simp [bres,no]
  rw [← b,← a]
  simp_rw [individual]
  unfold avg f
  rw [← mul_sum]
  ring

end StocLaw119
#print axioms StocLaw119.raw_spec
#print axioms StocLaw119.output_lt
#print axioms StocLaw119.individual
#print axioms StocLaw119.fixed_seed
