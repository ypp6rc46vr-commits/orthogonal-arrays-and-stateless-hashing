import Check119.StocLaw
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

namespace StocLaw119
open Finset
variable {m r A t : ℕ}

theorem fiber (hr : 0 < r) (hA : m*r ≤ A) {i : ℕ} (hi : i < m) (f : ℕ → ℚ) :
    (∑ w : Fin A, if w.val / r = i then f (w.val % r) else 0) =
      ∑ c ∈ range r, f c := by
  rw [← sum_filter]
  have up := (Nat.mul_le_mul_right r (show i+1 ≤ m from hi)).trans hA
  rw [Nat.succ_mul] at up
  apply sum_bij (fun w _ => w.val % r)
  · exact fun w _ => mem_range.mpr (Nat.mod_lt _ hr)
  · intro w hw v hv e
    have a := Nat.div_add_mod w.val r
    have b := Nat.div_add_mod v.val r
    rw [(mem_filter.mp hw).2,e] at a
    rw [(mem_filter.mp hv).2] at b
    exact Fin.ext (a.symm.trans b)
  · intro c hc
    have cl := mem_range.mp hc
    refine ⟨⟨i*r+c,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · exact Nat.div_eq_of_lt_le (by simp) (by simp [Nat.succ_mul,cl])
    · simp only [mul_comm i r,Nat.mul_add_mod,Nat.mod_eq_of_lt cl]
  · intros
    rfl

variable [NeZero A]
def readW (z : Fin t → Fin A) (i : ℕ) : Fin A :=
  if h : i < t then z ⟨i,h⟩ else 0

def avg (A t : ℕ) (g : (Fin t → Fin A) → ℚ) :=
  (∑ z, g z) / (A:ℚ)^t

theorem factor (f : ℕ → Fin A → ℚ) :
    avg A t (fun z => ∏ i ∈ range t, f i (readW z i)) =
    ∏ i ∈ range t, ((∑ w, f i w)/(A:ℚ)) := by
  unfold avg
  rw [prod_div_distrib,prod_const,card_range,← Fin.prod_univ_eq_prod_range
    (fun i => ∑ w, f i w) t,Fintype.prod_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  dsimp only
  rw [← Fin.prod_univ_eq_prod_range (fun i => f i (readW z i))]
  simp [readW]

def localScore (r k j : ℕ) (u v : ℕ → ℕ) (f : ℕ → ℕ → ℚ) (i : ℕ) (w : Fin A) :=
  if i < k then (if w.val / r = u i then f (u i) (w.val % r) else 0)
  else if i < k+j then (if w.val / r = v (i-k) then (1:ℚ) else 0)
  else 1

def labels (r : ℕ) (z : Fin t → Fin A) (i : ℕ) := (readW z i).val / r

def pay (r : ℕ) (f : ℕ → ℕ → ℚ) (z : Fin t → Fin A) (k : ℕ) :=
  ∏ i ∈ range k, f (labels r z i) ((readW z i).val % r)

theorem splitRange (g : ℕ → ℚ) (k j : ℕ) (hk : k+j ≤ t)
    (endval : ∀ i, k+j ≤ i → g i = 1) :
    (∏ i ∈ range t, g i) =
    (∏ i : Fin k, g i.val) * ∏ i : Fin j, g (k+i.val) := by
  rw [← prod_subset (range_mono hk) (fun i _ h => endval i
    (le_of_not_gt (mt mem_range.mpr h))),prod_range_add,Fin.prod_univ_eq_prod_range,
    Fin.prod_univ_eq_prod_range (fun i => g (k+i))]

theorem score_word (k j : ℕ) (u v : ℕ → ℕ) (f : ℕ → ℕ → ℚ) (z : Fin t → Fin A)
    (h : k+j ≤ t) :
    (∏ i ∈ range t, localScore r k j u v f i (readW z i)) =
      if (∀ i : Fin k, labels r z i.val = u i.val) ∧
        (∀ i : Fin j, labels r z (k+i.val) = v i.val) then pay r f z k else 0 := by
  rw [splitRange _ k j h (by intro i hi; simp [localScore,show ¬ i < k by omega,not_lt.mpr hi])]
  have a (i : Fin k) : localScore r k j u v f i.val (readW z i.val) =
      if labels r z i.val = u i.val then f (labels r z i.val) ((readW z i.val).val % r)
      else 0 := by
    unfold localScore labels
    rw [if_pos i.isLt]
    split <;> simp_all
  have b (i : Fin j) : localScore r k j u v f (k+i.val) (readW z (k+i.val)) =
      if labels r z (k+i.val) = v i.val then (1:ℚ) else 0 := by
    simp [localScore,labels,i.isLt]
  simp only [a,b,prod_ite_zero,mem_univ,true_implies,prod_const_one]
  unfold pay
  rw [← Fin.prod_univ_eq_prod_range (fun i => f (labels r z i) ((readW z i).val % r))]
  split <;> split <;> simp_all

theorem score_mean (k j : ℕ) (u v : ℕ → ℕ) (f : ℕ → ℕ → ℚ) (a : ℕ → ℚ)
    (h : k+j ≤ t) (hr : 0 < r) (hA : m*r ≤ A) (hu : ∀ i < k, u i < m)
    (hv : ∀ i < j, v i < m) (hf : ∀ i < m, (∑ c ∈ range r, f i c) = r * a i) :
    avg A t (fun z => ∏ i ∈ range t, localScore r k j u v f i (readW z i)) =
      ((r:ℚ)/A)^(k+j) * ∏ i : Fin k, a (u i.val) := by
  rw [factor (localScore r k j u v f)]
  let g := fun i => (∑ w : Fin A, localScore r k j u v f i w)/(A:ℚ)
  have zA : (A:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne A
  have last (i) (hi : k+j ≤ i) : g i = 1 := by
    simp [g,localScore,show ¬ i < k by omega,not_lt.mpr hi]
    exact div_self zA
  have first (i : Fin k) : g i.val = ((r:ℚ)/A)*a (u i.val) := by
    simp only [g,localScore,if_pos i.isLt]
    rw [fiber hr hA (hu _ i.isLt) (f (u i.val)),hf _ (hu _ i.isLt)]
    ring
  have back (i : Fin j) : g (k+i.val) = (r:ℚ)/A := by
    simp only [g,localScore,if_neg (show ¬ k+i.val < k by omega),
      if_pos (show k+i.val < k+j by omega),Nat.add_sub_cancel_left]
    rw [fiber hr hA (hv _ i.isLt) (fun _ => 1)]
    simp
  rw [splitRange g k j h last]
  simp only [first,back,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_add]
  ring

end StocLaw119
#print axioms StocLaw119.fiber
#print axioms StocLaw119.factor
#print axioms StocLaw119.splitRange
#print axioms StocLaw119.score_word
#print axioms StocLaw119.score_mean
