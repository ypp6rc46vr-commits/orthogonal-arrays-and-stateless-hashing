import Check119.StocColors
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Field.ZMod

open Finset Matrix
namespace StocLaw119
variable {m p t n r c : ℕ}

def missing (n r y : ℕ) : ℚ := if n-r ≤ y then 1 else 0

theorem replacement (hr : r ≤ n) {y : ℕ} (hy : y < n) :
    (∑ j ∈ range r, if n-r+j = y then (1:ℚ) else 0) = missing n r y := by
  by_cases he : n-r ≤ y
  · have e (j : ℕ) : n-r+j = y ↔ j = y-(n-r) := by omega
    simp only [missing,if_pos he,e,sum_ite_eq',mem_range,if_pos (show y-(n-r)<r by omega)]
  · have e (j : ℕ) : n-r+j ≠ y := by omega
    simp [missing,e,he]

theorem residue (hr : r ≤ n) (hc : 0 < c) (eq : p+r=n*c)
    {y : ℕ} (hy : y < n) :
    (∑ w : Fin p, if w.val % n = y then (1:ℚ) else 0) = c - missing n r y := by
  let l := if n-r ≤ y then c-1 else c
  have count : (l:ℚ) = c - missing n r y := by
    unfold l missing
    split <;> simp [Nat.cast_sub hc]
  have e (i : ℕ) : n*i+y < p ↔ i < l := by
    have sub : n*(c-1)+n = n*c := by rw [← Nat.mul_succ,show (c-1).succ = c by omega]
    by_cases h : n-r ≤ y
    · simp only [l,if_pos h]
      constructor
      · intro a
        by_contra! b
        have := Nat.mul_le_mul_left n b
        omega
      · intro a
        have u := Nat.mul_le_mul_left n (show i+1 ≤ c-1 from a)
        rw [Nat.mul_succ] at u
        omega
    · simp only [l,if_neg h]
      constructor
      · intro a
        by_contra! b
        have := Nat.mul_le_mul_left n b
        omega
      · intro a
        have u := Nat.mul_le_mul_left n (show i+1 ≤ c from a)
        rw [Nat.mul_succ] at u
        omega
  rw [← count,← sum_filter,show (l:ℚ) = ∑ _ ∈ range l, (1:ℚ) by simp]
  refine sum_bij (fun w _ => w.val / n) ?_ ?_ ?_ (by intros; rfl)
  · intro w hw
    have x := Nat.div_add_mod w.val n
    rw [(mem_filter.mp hw).2] at x
    exact mem_range.mpr ((e _).mp (x.symm ▸ w.isLt : n*(w.val/n)+y < p))
  · intro w hw v hv h
    dsimp only at h
    have a := Nat.div_add_mod w.val n
    have b := Nat.div_add_mod v.val n
    rw [(mem_filter.mp hw).2,h] at a
    rw [(mem_filter.mp hv).2] at b
    exact Fin.ext (a.symm.trans b)
  · intro i hi
    refine ⟨⟨n*i+y,(e i).mpr (mem_range.mp hi)⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simp [Nat.mod_eq_of_lt hy]
    · exact Nat.div_eq_of_lt_le (by simp [mul_comm]) (by simp [Nat.succ_mul,mul_comm i n,hy])

variable [Fact p.Prime]

def polynomial (w : Fin t → Fin p) (i : ℕ) : ZMod p :=
  ∑ j, (w j).val * (↑(i+1 : ℕ) : ZMod p)^j.val

def values (J : Finset ℕ) (w : Fin t → Fin p) (i : ↥J) : Fin p :=
  ⟨(polynomial w i.val).val, ZMod.val_lt _⟩

theorem interp (hp : m < p) {J : Finset ℕ} (hj : J ⊆ range m) (ht : J.card = t) :
    Function.Bijective (values (p:=p) (t:=t) J) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [ht]⟩
  intro w v he
  let u := J.orderIsoOfFin ht
  let x := fun i : Fin t => (↑((u i).val+1 : ℕ) : ZMod p)
  have lt (i) : (u i).val+1 < p := lt_of_le_of_lt (mem_range.mp (hj (u i).property)) hp
  have inj : Function.Injective x := by
    intro i j e
    have a := congrArg ZMod.val e
    simp only [x,ZMod.val_natCast_of_lt (lt _),Nat.add_right_cancel_iff] at a
    exact u.injective (Subtype.ext a)
  have z : (fun j => (↑(w j).val : ZMod p) - ↑(v j).val) = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro i
    simp only [sub_mul,sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact ZMod.val_injective p (congrArg Fin.val (congrFun he (u i)))
  funext j
  have e := congrArg ZMod.val (sub_eq_zero.mp (congrFun z j))
  rw [ZMod.val_natCast_of_lt (w j).isLt,ZMod.val_natCast_of_lt (v j).isLt] at e
  exact Fin.ext e

theorem polynomial_mean (hp : m < p) {J : Finset ℕ} (hj : J ⊆ range m) (ht : J.card = t)
    (f : ℕ → Fin p → ℚ) :
    avg p t (fun w => ∏ i : ↥J, f i.val (values J w i)) =
      ∏ i ∈ J, ((∑ b : Fin p, f i b) / (p:ℚ)) := by
  let e := Equiv.ofBijective _ (interp hp hj ht)
  unfold avg
  rw [Fintype.sum_equiv e (fun w => ∏ i : ↥J, f i.val (values J w i)) (fun z => ∏ i : ↥J, f i.val (z i)) (fun _ => rfl),
    ← Fintype.prod_sum (fun i : ↥J => f i.val),prod_div_distrib,prod_const,ht]
  rw [prod_coe_sort J (fun i => ∑ b : Fin p, f i b)]

end StocLaw119
#print axioms StocLaw119.replacement
#print axioms StocLaw119.residue
#print axioms StocLaw119.interp
#print axioms StocLaw119.polynomial_mean
