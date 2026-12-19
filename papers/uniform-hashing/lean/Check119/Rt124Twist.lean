import Check119.Rt124Cost
namespace Rt124
open Finset
variable {K : Type} [Field K] {p t : ℕ}

theorem twist (hp : 3<p) (a b : ℕ → K) (ma : a (3*t)=1) (mb : b (3*t)=1)
    (ne : ∃ j≤3*t,a j≠b j) (α β : K) (nz : α≠0 ∨ β≠0) :
    let e := if 3*t+2<p then 1 else p
    ∃ j≤3*t,α*a j+β*b j≠0 ∧ (∀ l≤3*t, j<l → α*a l+β*b l=0) ∧
      2≤2+e*j ∧ 2+e*j≤2+3*t*e ∧ ¬p∣2+e*j := by
  classical
  let S := (range (3*t+1)).filter (fun j => α*a j+β*b j≠0)
  have h : S.Nonempty := by
    by_cases r : α+β=0
    · have hβ : β= -α := by linear_combination r
      have hα : α≠0 := by intro l; rw [l,neg_zero] at hβ;exact nz.elim (· l) (· hβ)
      obtain ⟨j,hj,hn⟩ := ne
      refine ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
      rw [hβ,neg_mul,← sub_eq_add_neg,← mul_sub]
      exact mul_ne_zero hα (sub_ne_zero.mpr hn)
    exact ⟨3*t,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [ma,mb] using r⟩⟩
  obtain ⟨l,g⟩ := mem_filter.mp (max'_mem S h)
  have hl := Nat.le_of_lt_succ (mem_range.mp l)
  refine ⟨S.max' h,hl,g,?_,highest hp _ hl⟩
  intro i hi greater
  by_contra u
  exact greater.not_ge (le_max' S i (mem_filter.mpr ⟨mem_range.mpr (by omega),u⟩))

theorem quotient {y M p r : ℕ} (hy : y<M) (hp : 0<p) (pm : p≤M)
    (l : M^2≤p*r) (u : p*r<M^2+p) : y*r/M^2=y/p := by
  have hm : 0<M^2 := pow_pos (hp.trans_le pm) 2
  have h := Nat.mod_add_div y p
  have m := Nat.mod_lt y hp
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hm]
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    have a : y*p<M^2 := by nlinarith [Nat.mul_le_mul_left y pm,Nat.mul_lt_mul_of_pos_right hy (show 0<M by omega)]
    nlinarith only [a,Nat.mul_le_mul_left y u.le,
      Nat.mul_le_mul_right (M^2) (show y+1≤p*(y/p+1) by rw [mul_add,mul_one];omega)]
  rw [Nat.le_div_iff_mul_le hm]
  apply Nat.le_of_mul_le_mul_left _ hp
  nlinarith only [Nat.mul_le_mul_left y l,Nat.mul_le_mul_right (M^2) (Nat.mul_div_le y p)]

theorem retry {k L B p : ℕ} (big : 34≤L) (bk : k≤L) (sq : L^2≤B) (bp : p<2*B) :
    2*k*p<B^4 := by
  have l : 4*L<B := by nlinarith
  have b : 1≤B := by omega
  have v : B^2≤B^4 := Nat.pow_le_pow_right b (by decide)
  nlinarith [Nat.mul_le_mul_right p bk,Nat.mul_le_mul_left L bp.le,
    Nat.mul_lt_mul_of_pos_right l (show 0<B by omega)]
end Rt124
