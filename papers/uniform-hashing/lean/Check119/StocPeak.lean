import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Lemmas

/-! Deterministic part of the sparse sampler. Positions start at zero. -/
namespace StocPeak119
open Finset

variable (v : ℕ → Prop) (x : ℕ → ℕ) (t k j : ℕ)

/-- Length-k initial word is valid and strictly increasing. -/
def Good : Prop :=
  k ≤ t ∧ ∀ b < k, v (x b) ∧ ∀ a < b, x a < x b

/-- All k+j letters valid and distinct, and the last j strictly decreasing. -/
def Tail : Prop :=
  k+j ≤ t ∧ ∀ b < k+j, v (x b) ∧ ∀ a < b, x a ≠ x b ∧ (k ≤ a → x b < x a)

variable [DecidablePred v]

instance : Decidable (Good v x t k) := by unfold Good; infer_instance
instance : Decidable (Tail v x t k j) := by unfold Tail; infer_instance

def rise := Nat.findGreatest (Good v x t) t
def run := Nat.findGreatest (Tail v x t k) t
def pick :=
  let b := rise v x t
  if b = 0 then 0 else b - run v x t b % 2

omit [DecidablePred v] in
theorem good_mono {k j : ℕ} (h : Good v x t k) (le : j ≤ k) : Good v x t j :=
  ⟨le.trans h.1, fun b hb => h.2 b (hb.trans_le le)⟩

omit [DecidablePred v] in
theorem tail_mono {i j : ℕ} (h : Tail v x t k i) (le : j ≤ i) : Tail v x t k j :=
  ⟨(Nat.add_le_add_left le k).trans h.1, fun b hb =>
    h.2 b (hb.trans_le (Nat.add_le_add_left le k))⟩

omit [DecidablePred v] in
theorem initial_tail {j : ℕ} (h : Good v x t (k+j)) (le : j ≤ 1) : Tail v x t k j := by
  refine ⟨h.1,fun b hb => ⟨(h.2 b hb).1,fun a ha => ⟨((h.2 b hb).2 a ha).ne,?_⟩⟩⟩
  intro hk
  omega

theorem good_rise : Good v x t (rise v x t) :=
  Nat.findGreatest_spec (Nat.zero_le _) ⟨Nat.zero_le _,fun b hb => by omega⟩

theorem good_iff : Good v x t k ↔ k ≤ rise v x t :=
  ⟨fun h => Nat.le_findGreatest h.1 h,good_mono v x t (good_rise v x t)⟩

theorem tail_run (h : Good v x t k) : Tail v x t k (run v x t k) :=
  Nat.findGreatest_spec (Nat.zero_le _) (initial_tail v x t k h (by decide : 0 ≤ 1))

theorem tail_iff (h : Good v x t k) : Tail v x t k j ↔ j ≤ run v x t k :=
  ⟨fun a => Nat.le_findGreatest (by have := a.1; omega) a,
    tail_mono v x t k (tail_run v x t k h)⟩

theorem zero_run (e : rise v x t = 0) : run v x t 0 = 0 := by
  by_contra z
  have a := (tail_iff v x t 0 1 ((good_iff v x t 0).mpr (Nat.zero_le _))).mpr (by omega)
  have u : Good v x t 1 := by
    refine ⟨a.1,fun b hb => ⟨(a.2 b hb).1,fun i hi => ?_⟩⟩
    omega
  have := (good_iff v x t 1).mp u
  omega

theorem early (le : k+2 ≤ rise v x t) : run v x t k = 1 := by
  have h := (good_iff v x t k).mpr (by omega)
  have hl := (tail_iff v x t k 1 h).mp
    (initial_tail v x t k ((good_iff v x t (k+1)).mpr (by omega)) le_rfl)
  by_contra z
  have a := (tail_iff v x t k 2 h).mpr (by omega)
  exact lt_asymm (((good_rise v x t).2 (k+1) (by omega)).2 k (by omega))
    (((a.2 (k+1) (by omega)).2 k (by omega)).2 le_rfl)

/-- At the last rise, the only alternative cut puts the peak in the tail. -/
theorem move_peak (e : rise v x t = k+1) :
    Tail v x t k (j+1) ↔ Tail v x t (k+1) j := by
  have pk := (good_iff v x t (k+1)).mpr e.ge
  have z : k+(j+1) = k+1+j := by omega
  unfold Tail
  rw [z]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun i hi => ⟨(b i hi).1,fun r hr =>
      ⟨((b i hi).2 r hr).1,fun le => ((b i hi).2 r hr).2 (by omega)⟩⟩⟩
  rintro ⟨a,b⟩
  refine ⟨a,fun i hi => ⟨(b i hi).1,fun r hr => ⟨((b i hi).2 r hr).1,?_⟩⟩⟩
  intro le
  rcases le.eq_or_lt with h|h
  · subst r
    have ne := ((b (k+1) (by omega)).2 k (by omega)).1
    have drop : x (k+1) < x k := by
      by_contra fail
      have u : x k < x (k+1) := lt_of_le_of_ne (le_of_not_gt fail) ne
      have bad : Good v x t (k+2) := by
        refine ⟨by omega,fun c hc => ?_⟩
        rcases (show c ≤ k+1 by omega).eq_or_lt with h|h
        · subst c
          refine ⟨(b (k+1) (by omega)).1,fun d hd => ?_⟩
          rcases (show d ≤ k by omega).eq_or_lt with f|f
          · exact f.symm ▸ u
          · exact (((pk.2 k (by omega)).2 d f).trans u)
        exact pk.2 c h
      have := (good_iff v x t (k+2)).mp bad
      omega
    rcases (show k+1 ≤ i by omega).eq_or_lt with ei|ei
    · exact ei ▸ drop
    exact (((b i hi).2 (k+1) ei).2 le_rfl).trans drop
  exact ((b i hi).2 r hr).2 h

theorem penultimate (e : rise v x t = k+1) :
    run v x t k = run v x t (k+1)+1 := by
  have g := (good_iff v x t k).mpr (by omega)
  have h := (good_iff v x t (k+1)).mpr e.ge
  have a := (tail_iff v x t k _ g).mp
    ((move_peak v x t k _ e).mpr (tail_run v x t (k+1) h))
  have b := (tail_iff v x t (k+1) (run v x t k-1) h).mp
    ((move_peak v x t k _ e).mp (by rw [Nat.sub_add_cancel (by omega)]; exact tail_run v x t k g))
  omega

theorem pick_good : Good v x t (pick v x t) := by
  apply (good_iff v x t _).mpr
  unfold pick
  dsimp only
  split <;> omega

theorem pick_iff : k = pick v x t ↔ Good v x t k ∧ run v x t k % 2 = 0 := by
  by_cases g : Good v x t k
  · have le := (good_iff v x t k).mp g
    simp only [g,true_and,pick]
    by_cases e : rise v x t = 0
    · have : k = 0 := by omega
      simp [this,e,zero_run v x t e]
    rw [if_neg e]
    by_cases f : rise v x t = k
    · rw [f]; omega
    by_cases d : rise v x t = k+1
    · rw [d,penultimate v x t k d]; omega
    rw [early v x t k (by omega)]
    omega
  exact iff_of_false (fun e => g (e.symm ▸ pick_good v x t)) (fun a => g a.1)

theorem alt (n : ℕ) :
    (∑ i ∈ range (n+1), (-1:ℚ)^i) = if n%2=0 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',show (∑ i ∈ range (n+1), (-1:ℚ)^(i+1)) =
      -(∑ i ∈ range (n+1), (-1:ℚ)^i) by simp [pow_succ,sum_neg_distrib],ih]
    split <;> split <;> first | omega | simp

theorem score_pick :
    (∑ j ∈ range (t-k+1), if Good v x t k ∧ Tail v x t k j then (-1:ℚ)^j else 0) =
      if k = pick v x t then 1 else 0 := by
  by_cases g : Good v x t k
  · simp only [g,true_and,tail_iff v x t k _ g,pick_iff v x t k]
    rw [← alt]
    have le : run v x t k ≤ t-k := by have := (tail_run v x t k g).1; omega
    refine Eq.trans (sum_subset (s₁ := range (run v x t k+1)) (range_mono (by omega)) ?_).symm ?_
    · intro i _ hi
      rw [mem_range] at hi
      simp [show ¬ i ≤ run v x t k by omega]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    exact if_pos (by omega)
  simp [g,pick_iff v x t k]

end StocPeak119
#print axioms StocPeak119.good_iff
#print axioms StocPeak119.tail_iff
#print axioms StocPeak119.zero_run
#print axioms StocPeak119.early
#print axioms StocPeak119.move_peak
#print axioms StocPeak119.penultimate
#print axioms StocPeak119.pick_good
#print axioms StocPeak119.pick_iff
#print axioms StocPeak119.alt
#print axioms StocPeak119.score_pick
