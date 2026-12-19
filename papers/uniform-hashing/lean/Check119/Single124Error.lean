import Check119.Single124Root
import Check119.Single124Arc
namespace Single124
open Finset Polynomial StocLaw119
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {q A t m : ℕ} [NeZero A]

def centered (i j d : ℕ) : ℝ := (if (i+6-j)%6=d then 1 else 0)-1/6

def score (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ) (a b : Seed q A t) (d i : ℕ) : ℝ :=
  let y := T ι a.1 a.2 (x i)
  let z := T ι b.1 b.2 (x i)
  if i<q ∧ y≠0 ∧ z≠0 then centered (ell y) (ell z) d else 0

def delta (m : ℕ) (f g : ℕ → ℕ) (d : ℕ) : ℝ :=
  (((range m).filter (fun i => (f i+6-g i)%6=d)).card:ℝ)/m
def bad (m : ℕ) (ι : Fin q ≃ K) (x : ℕ → K) (a : Seed q A t) :=
  chosen m 5 a.1 ∪ ((range m).filter (fun i => T ι a.1 a.2 (x i)=0))

theorem few (ι : Fin q ≃ K) (x : ℕ → K) (a : Seed q A t)
    (ht : 1≤t) (inj : Set.InjOn x (range m)) :
    (bad m ι x a).card≤22*t := by
  have nz : poly ι a ≠ 0 := by
    intro e;have h := degreeT ht ι a;rw [e,natDegree_zero] at h;omega
  have z : ((range m).filter (fun i => T ι a.1 a.2 (x i)=0)).card ≤
      (poly ι a).roots.toFinset.card := by
    apply card_le_card_of_injOn x
    · intro i hi
      apply Multiset.mem_toFinset.mpr
      rw [mem_roots nz,IsRoot.def,actual]
      exact (mem_filter.mp hi).2
    exact inj.mono (filter_subset _ _)
  have k := z.trans ((Multiset.toFinset_card_le (m:=(poly ι a).roots)).trans (card_roots' _))
  rw [degreeT ht] at k
  exact (card_union_le _ _).trans ((Nat.add_le_add (valid m a.1).2.1 k).trans (by omega))

theorem exceptional (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ) (a b : Seed q A t)
    (ht : 1≤t) (hm : 1≤m) (mq : m≤q) (inj : Set.InjOn x (range m)) (d : ℕ) :
    |(delta m (output m ι x ell a) (output m ι x ell b) d-1/6)*m -
      ∑ i ∈ range m,score ι x ell a b d i|≤44*t := by
  let S := bad m ι x a ∪ bad m ι x b
  have c : S.card ≤ 44*t := (card_union_le _ _).trans
    ((Nat.add_le_add (few ι x a ht inj) (few ι x b ht inj)).trans (by omega))
  let f : Seed q A t → ℕ → ℕ := output m ι x ell
  have r : (delta m (f a) (f b) d-1/6)*m=∑ i ∈ range m, centered (f a i) (f b i) d := by
    have n : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
    simp only [delta,sub_mul,div_mul_cancel₀ _ n,centered,sum_sub_distrib,
      ← sum_filter,sum_const,nsmul_eq_mul,card_range,mul_one]
    ring
  rw [r,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have e (i : ℕ) (hi : i∈range m) :
      |centered (f a i) (f b i) d-score ι x ell a b d i| ≤ if i∈S then 1 else 0 := by
    by_cases h : i∈S
    · rw [if_pos h]
      simp only [score,centered]
      split_ifs <;> norm_num
    rw [if_neg h]
    have p := (mem_range.mp hi).trans_le mq
    simp only [S,bad,mem_union,mem_filter,hi,true_and,not_or] at h
    simp [score,p,h.1.2,h.2.2,f,output,state,h.1.1,h.2.1]
  apply (sum_le_sum e).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card (show (range m).filter (· ∈ S) ⊆ S from fun i hi => (mem_filter.mp hi).2)).trans c

def prefixSum (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n,f i

theorem remainder (f : ℕ → ℝ) (c : ∀ i,|f i|≤1) (m l : ℕ) (odd : l%2=1) :
    |prefixSum f m-prefixSum f (Six124.atGrid m l)|≤(l:ℝ)/2 := by
  have step (i : ℕ) : |prefixSum f ((i+1)*1)-prefixSum f (i*1)|≤1 := by
    simpa [prefixSum,sum_range_succ] using c i
  have h := Six124.tight odd m
  have a := Six124.walk (prefixSum f) 1 (by norm_num) 1 step m (Six124.atGrid m l) (l/2)
      (by unfold Six124.atGrid;omega) (by unfold Six124.atGrid;omega)
  simp only [mul_one] at a
  apply a.trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  exact_mod_cast (show l/2*2≤l by omega)

theorem full (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ) (a b : Seed q A t)
    (ht : 1≤t) (hm : 1≤m) (mq : m≤q) (inj : Set.InjOn x (range m)) (d : ℕ)
    {j l : ℕ} {s : ℝ} (pos : 0≤s) (odd : l%2=1) (scale : 10*m≤7^(j+1)*l)
    (bound : ∀ r≤j,∀ i : ℕ,
      |prefixSum (score ι x ell a b d) ((i+1)*(7^r*l)) -
       prefixSum (score ι x ell a b d) (i*(7^r*l))|≤35*t*s) :
    |delta m (output m ι x ell a) (output m ι x ell b) d-1/6| * m ≤
      44*t+(l:ℝ)/2+35*(1+3*(j:ℝ))*t*s := by
  apply estimate _ (by simp [prefixSum]) _ _ pos _ _ _ _ odd scale bound
    (exceptional ι x ell a b ht hm mq inj d)
  apply remainder _ _ _ _ odd
  intro i
  simp only [score,centered]
  split_ifs <;> norm_num
end
end Single124
