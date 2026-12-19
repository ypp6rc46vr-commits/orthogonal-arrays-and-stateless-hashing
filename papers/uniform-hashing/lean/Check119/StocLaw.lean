import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace StocLaw119
open Finset

def weight (U : Finset ℕ) (a b : ℕ → ℚ) (S : Finset ℕ) :=
  (∏ i ∈ S, a i) * ∏ i ∈ U \ S, b i

def signed (U : Finset ℕ) (t : ℕ) (p : ℚ) (g : Finset ℕ → ℚ) :=
  ∑ D ∈ U.powerset with D.card ≤ t, p^D.card *
    ∑ S ∈ D.powerset, (-1:ℚ)^(D \ S).card * g S

theorem difference (U D : Finset ℕ) (sub : D ⊆ U) (a b : ℕ → ℚ) :
    (∑ S ∈ D.powerset, (-1:ℚ)^(D \ S).card * weight U a b S) =
      (∏ i ∈ D, (a i - b i)) * ∏ i ∈ U \ D, b i := by
  simp only [sub_eq_add_neg,prod_add,sum_mul]
  apply sum_congr rfl
  intro S hs
  have sd := mem_powerset.mp hs
  have inc : D \ S ⊆ U \ S := sdiff_subset_sdiff sub Subset.rfl
  have e : (U \ S) \ (D \ S) = U \ D := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,fun u => h.2 ⟨u,h.1.2⟩⟩,
      fun h => ⟨⟨h.1,fun u => h.2 (sd u)⟩,fun u => h.2 u.1⟩⟩
  have pr := prod_sdiff (f:=b) inc
  rw [e] at pr
  rw [weight,← pr,prod_neg]
  ring

theorem project (U J : Finset ℕ) (t : ℕ) (p : ℚ) (a b : ℕ → ℚ)
    (size : J.card ≤ t) (out : ∀ i ∈ U, i ∉ J → a i = b i) :
    signed U t p (weight U a b) = ∏ i ∈ U, (p*a i + (1-p)*b i) := by
  let f := fun i => p*(a i-b i)
  have e : (fun i => p*a i + (1-p)*b i) = fun i => f i + b i := by
    funext i
    dsimp [f]
    ring
  unfold signed
  rw [e,prod_add]
  refine Eq.trans ?_ (sum_subset (filter_subset (fun D : Finset ℕ => D.card ≤ t) U.powerset) ?_)
  · apply sum_congr rfl
    intro D hD
    rw [difference _ _ (mem_powerset.mp (mem_filter.mp hD).1)]
    simp only [f,prod_mul_distrib,prod_const,mul_assoc]
  · intro D hD bad
    have z : ¬ D ⊆ J := fun h => bad (mem_filter.mpr ⟨hD,(card_le_card h).trans size⟩)
    obtain ⟨i,hi,hj⟩ := not_subset.mp z
    have hh := out i (mem_powerset.mp hD hi) hj
    rw [prod_eq_zero hi (show f i = 0 by simp [f,hh]),zero_mul]

theorem correction (A p r n c e : ℚ) (pa : p+r=A) (an : n*c=A)
    (hA : A ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) (hn : n ≠ 0) :
    r/A * (e/r) + (1-r/A)*((c-e)/p) = 1/n := by
  have h : 1-r/A = p/A := by field_simp; linarith
  rw [h]
  field_simp
  linarith

theorem hash_joint (U J : Finset ℕ) (hj : J ⊆ U) (t : ℕ) (ht : J.card ≤ t)
    (A p r n c : ℚ) (e a b : ℕ → ℚ) (pa : p+r=A) (an : n*c=A)
    (hA : A ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) (hn : n ≠ 0)
    (test : ∀ i ∈ J, a i = e i/r ∧ b i = (c-e i)/p)
    (out : ∀ i ∈ U, i ∉ J → a i = 1 ∧ b i = 1) :
    signed U t (r/A) (weight U a b) = (1/n)^J.card := by
  rw [project U J t _ a b ht (fun i h k => (out i h k).1.trans (out i h k).2.symm)]
  rw [← prod_sdiff hj]
  have tmp : (∏ i ∈ U \ J, (r/A*a i + (1-r/A)*b i)) = 1 := by
    apply prod_eq_one
    intro i hi
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    rw [(out i u v).1,(out i u v).2]
    ring
  rw [tmp,one_mul,← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [(test i hi).1,(test i hi).2]
  exact correction _ _ _ _ _ _ pa an hA hp hr hn

end StocLaw119
#print axioms StocLaw119.difference
#print axioms StocLaw119.project
#print axioms StocLaw119.correction
#print axioms StocLaw119.hash_joint
