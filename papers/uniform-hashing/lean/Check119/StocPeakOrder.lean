import Check119.StocPeakSets
import Mathlib.Data.Finset.Powerset

namespace StocPeak119
open Finset
variable (x : ℕ → ℕ) (m t : ℕ)

def front (k : ℕ) := (range k).image x

theorem front_mem {i k : ℕ} (h : i < k) : x i ∈ front x k :=
  mem_image_of_mem _ (mem_range.mpr h)

theorem front_card {k j : ℕ} (tail : Tail (· < m) x t k j) {a : ℕ} (le : a ≤ k+j) :
    (front x a).card = a := by
  unfold front
  rw [card_image_of_injOn,card_range]
  intro i hi b hb e
  have hi' := mem_range.mp hi
  have hb' := mem_range.mp hb
  rcases lt_trichotomy i b with h|h|h
  · exact (((tail.2 b (by omega)).2 i h).1 e).elim
  · exact h
  exact (((tail.2 i (by omega)).2 b h).1 e.symm).elim

theorem sorted_hit {D S : Finset ℕ} {k j : ℕ} (g : Good (· < m) x t k)
    (tail : Tail (· < m) x t k j)
    (h : S = front x k) (d : D = front x (k+j)) :
    D ⊆ range m ∧ D.card ≤ t ∧ S ⊆ D ∧ S.card = k ∧ (D \ S).card = j ∧ Hits x D S := by
  have dc : D.card = k+j := d ▸ front_card x m t tail le_rfl
  have sc : S.card = k := h ▸ front_card x m t tail (by omega)
  have sub : S ⊆ D := by rw [h,d]; unfold front; apply image_mono; exact range_mono (Nat.le_add_right k j)
  have rest := card_sdiff_add_card_eq_card sub
  have rc : (D \ S).card = j := by omega
  refine ⟨?_,dc.trans_le tail.1,sub,sc,rc,?_,?_⟩
  · rw [d]
    exact image_subset_iff.mpr fun i hi => mem_range.mpr (tail.2 i (mem_range.mp hi)).1
  · have eq := orderEmbOfFin_unique (s:=S) (f:=fun i : Fin S.card => x i.val) rfl
      (fun i => h.ge (front_mem x (by omega)))
      (by
        intro i b le
        exact (g.2 b.val (by omega)).2 i.val le)
    exact fun i => congrFun eq i
  · have eq := orderEmbOfFin_unique (s:=D \ S)
        (f:=fun i : Fin (D \ S).card => x (S.card+i.rev.val)) rfl
        (by
          intro i
          have u := i.rev.isLt
          refine mem_sdiff.mpr ⟨d.ge (front_mem x (by omega)),?_⟩
          intro a
          obtain ⟨b,hb,e⟩ := mem_image.mp (h.le a)
          have := mem_range.mp hb
          exact ((tail.2 (S.card+i.rev.val) (by omega)).2 b (by omega)).1 e)
        (by
          intro i l il
          have u := i.rev.isLt
          have lt : l.rev.val < i.rev.val := Fin.rev_lt_rev.mpr il
          exact ((tail.2 (S.card+i.rev.val) (by omega)).2 (S.card+l.rev.val)
            (by omega)).2 (by omega))
    intro l
    simpa only [Fin.rev_rev] using congrFun eq l.rev

theorem hit_cut {D S : Finset ℕ} (dm : D ⊆ range m) (dt : D.card ≤ t)
    (sub : S ⊆ D) (h : Hits x D S) :
    Good (· < m) x t S.card ∧ Tail (· < m) x t S.card (D \ S).card ∧
    front x S.card = S ∧ front x (S.card + (D \ S).card) = D := by
  let k := S.card
  let j := (D \ S).card
  have n : k+j = D.card := (add_comm k j).trans (card_sdiff_add_card_eq_card sub)
  have u (i : ℕ) (hi : i < k) : x i ∈ S := by
    rw [h.1 ⟨i,hi⟩]
    exact orderEmbOfFin_mem _ _ _
  have s (i : ℕ) (hi : i < k+j) (lo : k ≤ i) :
      x i = (D \ S).orderEmbOfFin rfl (⟨i-k,by omega⟩ : Fin j).rev := by
    simpa only [show S.card+(i-k) = i from Nat.add_sub_of_le lo] using
      h.2 (⟨i-k,by omega⟩ : Fin j)
  have v (i : ℕ) (hi : i < k+j) (lo : k ≤ i) : x i ∈ D \ S := by
    rw [s i hi lo]
    exact orderEmbOfFin_mem _ _ _
  have w (i : ℕ) (hi : i < k+j) : x i ∈ D := by
    rcases lt_or_ge i k with l|l
    · exact sub (u i l)
    exact (mem_sdiff.mp (v i hi l)).1
  have g : Good (· < m) x t k := by
    refine ⟨by omega,fun i hi => ⟨mem_range.mp (dm (sub (u i hi))),fun a ha => ?_⟩⟩
    have z := (S.orderEmbOfFin rfl).strictMono
      (show (⟨a,by omega⟩ : Fin k) < ⟨i,hi⟩ from ha)
    exact (h.1 ⟨a,by omega⟩).trans_lt (z.trans_eq (h.1 ⟨i,hi⟩).symm)
  have b : Tail (· < m) x t k j := by
    refine ⟨by omega,fun i hi => ⟨mem_range.mp (dm (w i hi)),fun a ha => ?_⟩⟩
    rcases lt_or_ge i k with l|l
    · exact ⟨((g.2 i l).2 a ha).ne,fun z => by omega⟩
    rcases lt_or_ge a k with b|b
    · exact ⟨fun e => (mem_sdiff.mp (v i hi l)).2 (e ▸ u a b),fun z => by omega⟩
    have lt : x i < x a := by
      rw [s i hi l,s a (by omega) b]
      apply ((D \ S).orderEmbOfFin rfl).strictMono
      apply Fin.rev_lt_rev.mpr
      exact show a-k < i-k by omega
    exact ⟨lt.ne',fun _ => lt⟩
  refine ⟨g,b,eq_of_subset_of_card_le (image_subset_iff.mpr
    (fun i hi => u i (mem_range.mp hi))) (front_card x m t b (by omega : k ≤ k+j)).ge,
    eq_of_subset_of_card_le (image_subset_iff.mpr (fun i hi => w i (mem_range.mp hi))) ?_⟩
  exact n.symm.trans_le (front_card x m t b le_rfl).ge

end StocPeak119

#print axioms StocPeak119.front_card
#print axioms StocPeak119.sorted_hit
#print axioms StocPeak119.hit_cut
