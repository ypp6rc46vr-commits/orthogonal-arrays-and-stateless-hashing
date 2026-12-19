import Check119.StocPeakOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace StocPeak119
open Finset

variable (x : ℕ → ℕ) (m t : ℕ) (g : ℕ → Finset ℕ → ℚ)

theorem score_sum :
    g (pick (· < m) x t) (front x (pick (· < m) x t)) =
    ∑ k ∈ range (t+1), ∑ j ∈ range (t-k+1),
      if Good (· < m) x t k ∧ Tail (· < m) x t k j then (-1:ℚ)^j * g k (front x k) else 0 := by
  have mem : pick (· < m) x t ∈ range (t+1) :=
    mem_range.mpr (Nat.lt_succ.mpr (pick_good (· < m) x t).1)
  rw [← if_pos mem (t := g (pick (· < m) x t) (front x (pick (· < m) x t))) (e := 0),
    ← sum_ite_eq' _ _ (fun k => g k (front x k))]
  apply sum_congr rfl
  intro k _
  have z := congrArg (fun r => r * g k (front x k)) (score_pick (· < m) x t k)
  simpa only [sum_mul,ite_mul,zero_mul,one_mul] using z.symm

theorem rearrange :
    g (pick (· < m) x t) ((range (pick (· < m) x t)).image x) =
    ∑ D ∈ (range m).powerset with D.card ≤ t, ∑ S ∈ D.powerset,
      if Hits x D S then (-1:ℚ)^(D \ S).card * g S.card S else 0 := by
  refine (score_sum x m t g).trans ?_
  rw [sum_sigma',sum_sigma',← sum_filter,← sum_filter]
  refine sum_bij' (fun a _ => ⟨front x (a.1+a.2),front x a.1⟩)
    (fun b _ => ⟨b.2.card,(b.1 \ b.2).card⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,j⟩ h
    obtain ⟨_,g',tail⟩ := mem_filter.mp h
    obtain ⟨dm,dt,sub,_,_,hit⟩ := sorted_hit x m t g' tail rfl rfl
    exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr dm,dt⟩,
      mem_powerset.mpr sub⟩,hit⟩
  · rintro ⟨D,S⟩ h
    simp only [mem_filter,mem_sigma,mem_powerset] at h
    obtain ⟨⟨⟨dm,dt⟩,sub⟩,hit⟩ := h
    obtain ⟨g',tail,_⟩ := hit_cut x m t dm dt sub hit
    have := tail.1
    exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr g'.1),
      mem_range.mpr (Nat.lt_succ.mpr (Nat.le_sub_of_add_le' this))⟩,g',tail⟩
  · rintro ⟨k,j⟩ h
    obtain ⟨_,g',tail⟩ := mem_filter.mp h
    obtain ⟨_,_,_,sc,rc,_⟩ := sorted_hit x m t g' tail rfl rfl
    simp only [sc,rc]
  · rintro ⟨D,S⟩ h
    simp only [mem_filter,mem_sigma,mem_powerset] at h
    obtain ⟨⟨⟨dm,dt⟩,sub⟩,hit⟩ := h
    obtain ⟨_,_,s,d⟩ := hit_cut x m t dm dt sub hit
    simp only [s,d]
  · rintro ⟨k,j⟩ h
    obtain ⟨_,g',tail⟩ := mem_filter.mp h
    obtain ⟨_,_,_,sc,rc,_⟩ := sorted_hit x m t g' tail rfl rfl
    simp only [sc,rc]

end StocPeak119
#print axioms StocPeak119.score_sum
#print axioms StocPeak119.rearrange
